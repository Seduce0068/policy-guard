#![forbid(unsafe_code)]
#![deny(warnings)]

use std::collections::{BTreeMap, BTreeSet};
use std::env;
use std::ffi::{OsStr, OsString};
use std::fs::{self, OpenOptions};
use std::io::{self, Read, Write};
use std::path::{Component, Path, PathBuf};
use std::process::{Command, ExitCode, Stdio};
use std::thread;
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

#[derive(Debug, Clone, PartialEq)]
enum JsonVal {
    Null,
    Bool(bool),
    Number(String),
    Str(String),
    Arr(Vec<JsonVal>),
    Obj(BTreeMap<String, JsonVal>),
}

impl JsonVal {
    fn as_str(&self) -> Option<&str> {
        match self {
            JsonVal::Str(s) => Some(s.as_str()),
            _ => None,
        }
    }

    fn as_obj(&self) -> Option<&BTreeMap<String, JsonVal>> {
        match self {
            JsonVal::Obj(m) => Some(m),
            _ => None,
        }
    }

    fn as_arr(&self) -> Option<&[JsonVal]> {
        match self {
            JsonVal::Arr(a) => Some(a.as_slice()),
            _ => None,
        }
    }
}

struct JsonParser<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> JsonParser<'a> {
    fn new(input: &'a str) -> Self {
        Self {
            bytes: input.as_bytes(),
            pos: 0,
        }
    }

    fn skip_ws(&mut self) {
        while self.pos < self.bytes.len() {
            match self.bytes[self.pos] {
                b' ' | b'\t' | b'\r' | b'\n' => self.pos += 1,
                _ => break,
            }
        }
    }

    fn peek(&mut self) -> Option<u8> {
        self.skip_ws();
        self.bytes.get(self.pos).copied()
    }

    fn parse_all(input: &str) -> Result<JsonVal, String> {
        let mut p = JsonParser::new(input);
        let val = p.parse_val()?;
        p.skip_ws();
        if p.pos != p.bytes.len() {
            return Err("trailing characters in JSON".to_string());
        }
        Ok(val)
    }

    fn parse_val(&mut self) -> Result<JsonVal, String> {
        match self.peek() {
            Some(b'{') => self.parse_obj(),
            Some(b'[') => self.parse_arr(),
            Some(b'"') => self.parse_str().map(JsonVal::Str),
            Some(b't') => self.expect_lit(b"true", JsonVal::Bool(true)),
            Some(b'f') => self.expect_lit(b"false", JsonVal::Bool(false)),
            Some(b'n') => self.expect_lit(b"null", JsonVal::Null),
            Some(c) if c == b'-' || c.is_ascii_digit() => self.parse_num(),
            Some(c) => Err(format!("unexpected byte in JSON: 0x{c:02x}")),
            None => Err("unexpected EOF in JSON".to_string()),
        }
    }

    fn expect_lit(&mut self, lit: &[u8], val: JsonVal) -> Result<JsonVal, String> {
        self.skip_ws();
        if self.bytes[self.pos..].starts_with(lit) {
            self.pos += lit.len();
            Ok(val)
        } else {
            Err("invalid JSON literal".to_string())
        }
    }

    fn parse_num(&mut self) -> Result<JsonVal, String> {
        self.skip_ws();
        let start = self.pos;
        if self.bytes.get(self.pos) == Some(&b'-') {
            self.pos += 1;
        }
        let mut has_digit = false;
        while let Some(&b) = self.bytes.get(self.pos) {
            if b.is_ascii_digit() || matches!(b, b'.' | b'e' | b'E' | b'+' | b'-') {
                if b.is_ascii_digit() {
                    has_digit = true;
                }
                self.pos += 1;
            } else {
                break;
            }
        }
        if !has_digit {
            return Err("invalid JSON number".to_string());
        }
        let s = std::str::from_utf8(&self.bytes[start..self.pos])
            .map_err(|_| "invalid utf-8 in number".to_string())?;
        Ok(JsonVal::Number(s.to_string()))
    }

    fn parse_hex4(&mut self) -> Result<u16, String> {
        if self.pos + 4 > self.bytes.len() {
            return Err("incomplete \\uXXXX escape".to_string());
        }
        let hex = std::str::from_utf8(&self.bytes[self.pos..self.pos + 4])
            .map_err(|_| "invalid utf-8 in \\u escape".to_string())?;
        let val = u16::from_str_radix(hex, 16)
            .map_err(|_| format!("invalid hex digits in \\u escape: {hex}"))?;
        self.pos += 4;
        Ok(val)
    }

    fn parse_str(&mut self) -> Result<String, String> {
        self.skip_ws();
        if self.bytes.get(self.pos) != Some(&b'"') {
            return Err("expected '\"'".to_string());
        }
        self.pos += 1;
        let mut out = String::new();
        while self.pos < self.bytes.len() {
            let b = self.bytes[self.pos];
            if b == b'"' {
                self.pos += 1;
                return Ok(out);
            }
            if b == b'\\' {
                self.pos += 1;
                if self.pos >= self.bytes.len() {
                    return Err("unterminated escape".to_string());
                }
                let esc = self.bytes[self.pos];
                self.pos += 1;
                match esc {
                    b'"' => out.push('"'),
                    b'\\' => out.push('\\'),
                    b'/' => out.push('/'),
                    b'b' => out.push('\u{0008}'),
                    b'f' => out.push('\u{000c}'),
                    b'n' => out.push('\n'),
                    b'r' => out.push('\r'),
                    b't' => out.push('\t'),
                    b'u' => {
                        let code = self.parse_hex4()?;
                        if (0xD800..=0xDBFF).contains(&code) {
                            if self.pos + 2 <= self.bytes.len()
                                && self.bytes[self.pos] == b'\\'
                                && self.bytes[self.pos + 1] == b'u'
                            {
                                self.pos += 2;
                                let low = self.parse_hex4()?;
                                if (0xDC00..=0xDFFF).contains(&low) {
                                    let combined = 0x10000
                                        + (((code as u32 - 0xD800) << 10) | (low as u32 - 0xDC00));
                                    if let Some(ch) = char::from_u32(combined) {
                                        out.push(ch);
                                        continue;
                                    }
                                }
                            }
                            out.push(char::REPLACEMENT_CHARACTER);
                        } else if let Some(ch) = char::from_u32(code as u32) {
                            out.push(ch);
                        } else {
                            out.push(char::REPLACEMENT_CHARACTER);
                        }
                    }
                    other => return Err(format!("unknown JSON escape: \\{}", other as char)),
                }
            } else if b < 0x20 {
                return Err("control character in JSON string".to_string());
            } else {
                let start = self.pos;
                while self.pos < self.bytes.len() {
                    let c = self.bytes[self.pos];
                    if c == b'"' || c == b'\\' || c < 0x20 {
                        break;
                    }
                    self.pos += 1;
                }
                let chunk = std::str::from_utf8(&self.bytes[start..self.pos])
                    .map_err(|_| "invalid utf-8 in JSON string".to_string())?;
                out.push_str(chunk);
            }
        }
        Err("unterminated JSON string".to_string())
    }

    fn parse_arr(&mut self) -> Result<JsonVal, String> {
        self.skip_ws();
        self.pos += 1; // '['
        let mut items = Vec::new();
        if self.peek() == Some(b']') {
            self.pos += 1;
            return Ok(JsonVal::Arr(items));
        }
        loop {
            items.push(self.parse_val()?);
            match self.peek() {
                Some(b',') => self.pos += 1,
                Some(b']') => {
                    self.pos += 1;
                    break;
                }
                _ => return Err("expected ',' or ']' in array".to_string()),
            }
        }
        Ok(JsonVal::Arr(items))
    }

    fn parse_obj(&mut self) -> Result<JsonVal, String> {
        self.skip_ws();
        self.pos += 1; // '{'
        let mut map = BTreeMap::new();
        if self.peek() == Some(b'}') {
            self.pos += 1;
            return Ok(JsonVal::Obj(map));
        }
        loop {
            let key = self.parse_str()?;
            if self.peek() != Some(b':') {
                return Err("expected ':' in object".to_string());
            }
            self.pos += 1;
            let val = self.parse_val()?;
            map.insert(key, val);
            match self.peek() {
                Some(b',') => self.pos += 1,
                Some(b'}') => {
                    self.pos += 1;
                    break;
                }
                _ => return Err("expected ',' or '}' in object".to_string()),
            }
        }
        Ok(JsonVal::Obj(map))
    }
}

fn escape_json(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum DecisionKind {
    Allow,
    ForceAsk,
    Deny,
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct HookDecision {
    kind: DecisionKind,
    reason: String,
}

impl HookDecision {
    fn allow() -> Self {
        Self {
            kind: DecisionKind::Allow,
            reason: String::new(),
        }
    }

    fn force_ask(reason: impl Into<String>) -> Self {
        Self {
            kind: DecisionKind::ForceAsk,
            reason: reason.into(),
        }
    }

    fn deny(reason: impl Into<String>) -> Self {
        Self {
            kind: DecisionKind::Deny,
            reason: reason.into(),
        }
    }

    fn to_json(&self) -> String {
        match self.kind {
            DecisionKind::Allow => "{\"decision\":\"allow\"}".to_string(),
            DecisionKind::ForceAsk => format!(
                "{{\"decision\":\"force_ask\",\"reason\":\"{}\"}}",
                escape_json(&self.reason)
            ),
            DecisionKind::Deny => format!(
                "{{\"decision\":\"deny\",\"reason\":\"{}\"}}",
                escape_json(&self.reason)
            ),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct Segment {
    tokens: Vec<String>,
    redirect_targets: Vec<String>,
    write_redirect_targets: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct ParserRedirect {
    value: String,
    is_write: bool,
}

fn decode_ansi_c_quote_bytes(chars: &[char], start: usize) -> (Vec<u8>, usize) {
    let mut out_bytes: Vec<u8> = Vec::new();
    let push_char = |buf: &mut Vec<u8>, ch: char| {
        let mut tmp = [0u8; 4];
        buf.extend_from_slice(ch.encode_utf8(&mut tmp).as_bytes());
    };
    let mut i = start;
    while i < chars.len() {
        let c = chars[i];
        if c == '\'' {
            return (out_bytes, i + 1);
        }
        if c == '\\' && i + 1 < chars.len() {
            let esc = chars[i + 1];
            i += 2;
            match esc {
                '\'' => out_bytes.push(b'\''),
                '"' => out_bytes.push(b'"'),
                '\\' => out_bytes.push(b'\\'),
                'a' => out_bytes.push(0x07),
                'b' => out_bytes.push(0x08),
                'e' | 'E' => out_bytes.push(0x1b),
                'f' => out_bytes.push(0x0c),
                'n' => out_bytes.push(b'\n'),
                'r' => out_bytes.push(b'\r'),
                't' => out_bytes.push(b'\t'),
                'v' => out_bytes.push(0x0b),
                'x' => {
                    let mut hex = String::new();
                    while i < chars.len() && hex.len() < 2 && chars[i].is_ascii_hexdigit() {
                        hex.push(chars[i]);
                        i += 1;
                    }
                    if let Ok(val) = u8::from_str_radix(&hex, 16) {
                        out_bytes.push(val);
                    }
                }
                'u' | 'U' => {
                    let max_len = if esc == 'u' { 4 } else { 8 };
                    let mut hex = String::new();
                    while i < chars.len() && hex.len() < max_len && chars[i].is_ascii_hexdigit() {
                        hex.push(chars[i]);
                        i += 1;
                    }
                    if let Ok(val) = u32::from_str_radix(&hex, 16)
                        && let Some(ch) = char::from_u32(val)
                    {
                        push_char(&mut out_bytes, ch);
                    }
                }
                '0'..='7' => {
                    let mut oct = String::new();
                    oct.push(esc);
                    while i < chars.len() && oct.len() < 3 && matches!(chars[i], '0'..='7') {
                        oct.push(chars[i]);
                        i += 1;
                    }
                    if let Ok(val) = u8::from_str_radix(&oct, 8) {
                        out_bytes.push(val);
                    }
                }
                other => {
                    out_bytes.push(b'\\');
                    push_char(&mut out_bytes, other);
                }
            }
            continue;
        }
        push_char(&mut out_bytes, c);
        i += 1;
    }
    (out_bytes, i)
}

fn split_shell_segments(cmd: &str) -> Vec<Segment> {
    let chars: Vec<char> = cmd.chars().collect();
    let mut segments: Vec<Segment> = Vec::new();
    let mut current_tokens: Vec<String> = Vec::new();
    let mut current_redirects: Vec<ParserRedirect> = Vec::new();
    let mut current_tok = String::new();
    let mut pending_ansi_bytes: Vec<u8> = Vec::new();
    let mut in_token = false;
    let mut tok_had_quotes = false;
    let mut skip_next_redirect_target: Option<bool> = None;
    let mut in_single = false;
    let mut in_double = false;
    let mut i = 0;

    let flush_ansi = |tok: &mut String, pending: &mut Vec<u8>| {
        if !pending.is_empty() {
            tok.push_str(&String::from_utf8_lossy(pending));
            pending.clear();
        }
    };
    let flush_tok = |tok: &mut String,
                     pending: &mut Vec<u8>,
                     active: &mut bool,
                     had_quotes: &mut bool,
                     skip_redir: &mut Option<bool>,
                     tokens: &mut Vec<String>,
                     redirects: &mut Vec<ParserRedirect>| {
        flush_ansi(tok, pending);
        if *active || !tok.is_empty() {
            let val = std::mem::take(tok);
            *active = false;
            *had_quotes = false;
            if let Some(is_write) = *skip_redir {
                *skip_redir = None;
                redirects.push(ParserRedirect { value: val, is_write });
            } else {
                tokens.push(val);
            }
        }
    };
    let flush_seg = |tokens: &mut Vec<String>,
                     redirects: &mut Vec<ParserRedirect>,
                     skip_redir: &mut Option<bool>,
                     segments: &mut Vec<Segment>| {
        *skip_redir = None;
        if !tokens.is_empty() || !redirects.is_empty() {
            let redirect_targets: Vec<String> = redirects
                .iter()
                .map(|r| r.value.clone())
                .collect();
            let write_redirect_targets: Vec<String> = redirects
                .iter()
                .filter(|r| r.is_write)
                .map(|r| r.value.clone())
                .collect();
            redirects.clear();
            segments.push(Segment {
                tokens: std::mem::take(tokens),
                redirect_targets,
                write_redirect_targets,
            });
        }
    };

    while i < chars.len() {
        let c = chars[i];
        if in_single {
            if c == '\'' {
                in_single = false;
            } else {
                flush_ansi(&mut current_tok, &mut pending_ansi_bytes);
                current_tok.push(c);
            }
            i += 1;
            continue;
        }
        if in_double {
            if c == '"' {
                in_double = false;
                i += 1;
                continue;
            }
            if c == '\\' && i + 1 < chars.len() {
                let next = chars[i + 1];
                if matches!(next, '"' | '\\' | '$' | '`' | '\n') {
                    if next != '\n' {
                        flush_ansi(&mut current_tok, &mut pending_ansi_bytes);
                        current_tok.push(next);
                    }
                    i += 2;
                    continue;
                }
            }
            flush_ansi(&mut current_tok, &mut pending_ansi_bytes);
            current_tok.push(c);
            i += 1;
            continue;
        }

        match c {
            '#' if !in_token && current_tok.is_empty() => {
                while i < chars.len() && chars[i] != '\n' {
                    i += 1;
                }
            }
            '\\' => {
                in_token = true;
                tok_had_quotes = true;
                if i + 1 < chars.len() {
                    let next = chars[i + 1];
                    if next != '\n' {
                        flush_ansi(&mut current_tok, &mut pending_ansi_bytes);
                        current_tok.push(next);
                    }
                    i += 2;
                } else {
                    i += 1;
                }
            }
            '\'' => {
                in_single = true;
                in_token = true;
                tok_had_quotes = true;
                i += 1;
            }
            '"' => {
                in_double = true;
                in_token = true;
                tok_had_quotes = true;
                i += 1;
            }
            '$' if i + 1 < chars.len() && chars[i + 1] == '\'' => {
                in_token = true;
                tok_had_quotes = true;
                let (decoded_bytes, next_i) = decode_ansi_c_quote_bytes(&chars, i + 2);
                pending_ansi_bytes.extend_from_slice(&decoded_bytes);
                i = next_i;
            }
            '$' if i + 1 < chars.len() && chars[i + 1] == '"' => {
                in_double = true;
                in_token = true;
                tok_had_quotes = true;
                i += 2;
            }
            ' ' | '\t' | '\r' => {
                flush_tok(
                    &mut current_tok,
                    &mut pending_ansi_bytes,
                    &mut in_token,
                    &mut tok_had_quotes,
                    &mut skip_next_redirect_target,
                    &mut current_tokens,
                    &mut current_redirects,
                );
                i += 1;
            }
            ';' | '\n' => {
                flush_tok(
                    &mut current_tok,
                    &mut pending_ansi_bytes,
                    &mut in_token,
                    &mut tok_had_quotes,
                    &mut skip_next_redirect_target,
                    &mut current_tokens,
                    &mut current_redirects,
                );
                flush_seg(&mut current_tokens, &mut current_redirects, &mut skip_next_redirect_target, &mut segments);
                i += 1;
            }
            '&' if i + 1 < chars.len() && chars[i + 1] == '>' => {
                flush_tok(
                    &mut current_tok,
                    &mut pending_ansi_bytes,
                    &mut in_token,
                    &mut tok_had_quotes,
                    &mut skip_next_redirect_target,
                    &mut current_tokens,
                    &mut current_redirects,
                );
                if i + 2 < chars.len() && chars[i + 2] == '>' {
                    i += 3;
                } else {
                    i += 2;
                }
                skip_next_redirect_target = Some(true);
            }
            '&' => {
                flush_tok(
                    &mut current_tok,
                    &mut pending_ansi_bytes,
                    &mut in_token,
                    &mut tok_had_quotes,
                    &mut skip_next_redirect_target,
                    &mut current_tokens,
                    &mut current_redirects,
                );
                flush_seg(&mut current_tokens, &mut current_redirects, &mut skip_next_redirect_target, &mut segments);
                if i + 1 < chars.len() && chars[i + 1] == '&' {
                    i += 2;
                } else {
                    i += 1;
                }
            }
            '|' => {
                flush_tok(
                    &mut current_tok,
                    &mut pending_ansi_bytes,
                    &mut in_token,
                    &mut tok_had_quotes,
                    &mut skip_next_redirect_target,
                    &mut current_tokens,
                    &mut current_redirects,
                );
                flush_seg(&mut current_tokens, &mut current_redirects, &mut skip_next_redirect_target, &mut segments);
                if i + 1 < chars.len() && chars[i + 1] == '|' {
                    i += 2;
                } else {
                    i += 1;
                }
            }
            '<' | '>' if i + 1 < chars.len() && chars[i + 1] == '(' => {
                // Process substitution `<(...)` / `>(...)`: split so the inner command is evaluated.
                flush_tok(
                    &mut current_tok,
                    &mut pending_ansi_bytes,
                    &mut in_token,
                    &mut tok_had_quotes,
                    &mut skip_next_redirect_target,
                    &mut current_tokens,
                    &mut current_redirects,
                );
                flush_seg(&mut current_tokens, &mut current_redirects, &mut skip_next_redirect_target, &mut segments);
                i += 2;
            }
            '<' | '>' => {
                // Shell redirection: discard preceding unquoted fd digits (e.g. `2>` in `2>&1`).
                if !tok_had_quotes
                    && pending_ansi_bytes.is_empty()
                    && !current_tok.is_empty()
                    && current_tok.chars().all(|ch| ch.is_ascii_digit())
                {
                    current_tok.clear();
                    in_token = false;
                } else {
                    flush_tok(
                        &mut current_tok,
                        &mut pending_ansi_bytes,
                        &mut in_token,
                        &mut tok_had_quotes,
                        &mut skip_next_redirect_target,
                        &mut current_tokens,
                        &mut current_redirects,
                    );
                }
                let is_write = if c == '>' {
                    !(i + 1 < chars.len() && chars[i + 1] == '&')
                } else {
                    i + 1 < chars.len()
                        && chars[i + 1] == '>'
                        && !(i + 2 < chars.len() && chars[i + 2] == '>')
                };
                if c == '<' && i + 2 < chars.len() && chars[i + 1] == '<' && (chars[i + 2] == '<' || chars[i + 2] == '-') {
                    i += 3;
                } else if i + 1 < chars.len()
                    && matches!(
                        (c, chars[i + 1]),
                        ('>', '>') | ('>', '|') | ('>', '&') | ('<', '<') | ('<', '>') | ('<', '&')
                    )
                {
                    i += 2;
                } else {
                    i += 1;
                }
                skip_next_redirect_target = Some(is_write);
            }
            '(' | ')' | '{' | '}' => {
                flush_tok(
                    &mut current_tok,
                    &mut pending_ansi_bytes,
                    &mut in_token,
                    &mut tok_had_quotes,
                    &mut skip_next_redirect_target,
                    &mut current_tokens,
                    &mut current_redirects,
                );
                flush_seg(&mut current_tokens, &mut current_redirects, &mut skip_next_redirect_target, &mut segments);
                i += 1;
            }
            '$' if i + 1 < chars.len() && chars[i + 1] == '{' => {
                in_token = true;
                flush_ansi(&mut current_tok, &mut pending_ansi_bytes);
                current_tok.push('$');
                current_tok.push('{');
                i += 2;
                let mut brace_depth = 1usize;
                while i < chars.len() && brace_depth > 0 {
                    let bc = chars[i];
                    if bc == '\\' && i + 1 < chars.len() {
                        current_tok.push(bc);
                        current_tok.push(chars[i + 1]);
                        i += 2;
                        continue;
                    }
                    if bc == '{' {
                        brace_depth += 1;
                    } else if bc == '}' {
                        brace_depth -= 1;
                    }
                    current_tok.push(bc);
                    i += 1;
                }
            }
            _ => {
                in_token = true;
                flush_ansi(&mut current_tok, &mut pending_ansi_bytes);
                current_tok.push(c);
                i += 1;
            }
        }
    }

    flush_tok(
        &mut current_tok,
        &mut pending_ansi_bytes,
        &mut in_token,
        &mut tok_had_quotes,
        &mut skip_next_redirect_target,
        &mut current_tokens,
        &mut current_redirects,
    );
    flush_seg(&mut current_tokens, &mut current_redirects, &mut skip_next_redirect_target, &mut segments);
    segments
}

struct HeredocSpec {
    delimiter: String,
    strip_tabs: bool,
    quoted: bool,
}

fn is_inert_heredoc_sink_cmd(base: &str) -> bool {
    matches!(
        base,
        "cat"
            | "tee"
            | "gh"
            | "git"
            | "head"
            | "tail"
            | "grep"
            | "rg"
            | "wc"
            | "sort"
            | "diff"
            | "tr"
            | "cut"
            | "jq"
            | "base64"
            | "sha256sum"
            | "md5sum"
    )
}

/// Parse quoted heredoc operators (`<<'EOF'`, `<<"EOF"`, `<<\EOF`, `<<-'EOF'`) on a single
/// simple shell header line. Returns `None` (fail-closed) if the line contains any unquoted
/// control/grouping/comment/substitution metacharacter (`|`, `;`, `&`, `(`, `)`, `{`, `}`,
/// `` ` ``, `#`), ANSI-C quote (`$'`), trailing backslash continuation (`\`), unclosed quote,
/// unquoted/malformed heredoc delimiter, wrapper prefix, or non-allowlisted command.
fn parse_inert_quoted_heredocs_on_line(line: &str) -> Option<Vec<HeredocSpec>> {
    let trimmed_eol = line.trim_end_matches(['\r', '\n']);
    if trimmed_eol.ends_with('\\') || trimmed_eol.contains("$'") || trimmed_eol.contains("$\"") {
        // Reject backslash line continuations, ANSI-C quotes (`$'...'`), and Bash locale
        // quotes (`$"..."`) on heredoc header lines to prevent parser-differential bypasses.
        return None;
    }

    let chars: Vec<char> = line.chars().collect();
    let mut specs = Vec::new();
    let mut in_single = false;
    let mut in_double = false;
    let mut i = 0;

    while i < chars.len() {
        let c = chars[i];
        if in_single {
            if c == '\'' {
                in_single = false;
            }
            i += 1;
            continue;
        }
        if c == '\\' {
            i += if i + 1 < chars.len() { 2 } else { 1 };
            continue;
        }
        if !in_double && c == '\'' {
            in_single = true;
            i += 1;
            continue;
        }
        if c == '"' {
            in_double = !in_double;
            i += 1;
            continue;
        }
        if in_double {
            i += 1;
            continue;
        }
        if matches!(c, '|' | ';' | '&' | '(' | ')' | '{' | '}' | '`' | '#')
            || (c == '$' && i + 1 < chars.len() && chars[i + 1] == '(')
        {
            // Reject pipes, compound operators, subshells/groups, process/command substitutions,
            // and inline comments on heredoc header lines (fail-closed).
            return None;
        }
        if c == '<' && i + 1 < chars.len() && chars[i + 1] == '<' {
            if i + 2 < chars.len() && chars[i + 2] == '<' {
                i += 3;
                continue;
            }
            i += 2;
            let mut strip_tabs = false;
            if i < chars.len() && chars[i] == '-' {
                strip_tabs = true;
                i += 1;
            }
            while i < chars.len() && matches!(chars[i], ' ' | '\t') {
                i += 1;
            }
            let mut delimiter = String::new();
            let mut quoted = false;
            let mut d_single = false;
            let mut d_double = false;
            while i < chars.len() {
                let dc = chars[i];
                if d_single {
                    if dc == '\'' {
                        d_single = false;
                    } else {
                        delimiter.push(dc);
                    }
                    i += 1;
                    continue;
                }
                if d_double {
                    if dc == '"' {
                        d_double = false;
                        i += 1;
                        continue;
                    }
                    if dc == '\\' && i + 1 < chars.len() {
                        delimiter.push(chars[i + 1]);
                        i += 2;
                        continue;
                    }
                    delimiter.push(dc);
                    i += 1;
                    continue;
                }
                if matches!(
                    dc,
                    ' ' | '\t' | ';' | '&' | '|' | '<' | '>' | '(' | ')' | '#' | '\r' | '\n'
                ) {
                    break;
                }
                if dc == '\'' {
                    quoted = true;
                    d_single = true;
                    i += 1;
                    continue;
                }
                if dc == '"' {
                    quoted = true;
                    d_double = true;
                    i += 1;
                    continue;
                }
                if dc == '\\' && i + 1 < chars.len() {
                    quoted = true;
                    delimiter.push(chars[i + 1]);
                    i += 2;
                    continue;
                }
                delimiter.push(dc);
                i += 1;
            }
            if d_single
                || d_double
                || delimiter.is_empty()
                || !delimiter.chars().all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '-')
            {
                return None;
            }
            specs.push(HeredocSpec {
                delimiter,
                strip_tabs,
                quoted,
            });
            continue;
        }
        i += 1;
    }

    if in_single || in_double || specs.is_empty() || specs.iter().any(|s| !s.quoted) {
        return None;
    }

    let segs = split_shell_segments(line);
    if segs.len() != 1 {
        // Require a single unambiguous command on the heredoc header line so compound lines
        // like `cat /dev/null; env bash <<'EOF'` cannot smuggle an interpreter: fail-closed.
        return None;
    }
    let seg = &segs[0];
    let stripped = strip_command_prefixes(&seg.tokens);
    if stripped.is_empty() || stripped.len() != seg.tokens.len() {
        // Reject wrapper prefixes (`env`, `command`, `timeout`, `nohup`, `sudo`, etc.).
        return None;
    }
    if !is_inert_heredoc_sink_cmd(basename(&stripped[0])) {
        return None;
    }
    Some(specs)
}

/// Track unquoted line-level shell quote/continuation state across lines so a heredoc operator
/// inside a multi-line quoted string or backslash continuation is never misparsed as a header.
fn advance_line_quote_state(line: &str, in_single: &mut bool, in_double: &mut bool) -> bool {
    let chars: Vec<char> = line.trim_end_matches(['\r', '\n']).chars().collect();
    let mut i = 0;
    while i < chars.len() {
        let c = chars[i];
        if *in_single {
            if c == '\'' {
                *in_single = false;
            }
            i += 1;
            continue;
        }
        if c == '\\' {
            if i + 1 == chars.len() {
                return true; // trailing line continuation
            }
            i += 2;
            continue;
        }
        if !*in_double && c == '\'' {
            *in_single = true;
        } else if c == '"' {
            *in_double = !*in_double;
        }
        i += 1;
    }
    false
}

/// Strip quoted heredoc bodies attached to allowlisted non-executing data-sink commands
/// (e.g. `cat > note.md <<'EOF'`) so literal Markdown backticks like `` `git reset --hard` ``
/// do not trigger false-positive command-substitution or segment matches.
fn strip_inert_quoted_heredoc_bodies(cmd: &str) -> String {
    if !cmd.contains("<<") || !cmd.contains('\n') {
        return cmd.to_string();
    }
    let lines: Vec<&str> = cmd.split_inclusive('\n').collect();
    let mut out = String::with_capacity(cmd.len());
    let mut idx = 0;
    let mut in_single = false;
    let mut in_double = false;
    let mut prev_continued = false;

    while idx < lines.len() {
        let line = lines[idx];
        out.push_str(line);
        idx += 1;

        let eligible = !in_single && !in_double && !prev_continued;
        prev_continued = advance_line_quote_state(line, &mut in_single, &mut in_double);
        if !eligible || in_single || in_double || prev_continued {
            continue;
        }

        if let Some(specs) = parse_inert_quoted_heredocs_on_line(line) {
            let mut probe = idx;
            let mut all_closed = true;
            for spec in &specs {
                let mut found = false;
                while probe < lines.len() {
                    let candidate = lines[probe].trim_end_matches(['\r', '\n']);
                    let normalized = if spec.strip_tabs {
                        candidate.trim_start_matches('\t')
                    } else {
                        candidate
                    };
                    probe += 1;
                    if normalized == spec.delimiter {
                        found = true;
                        break;
                    }
                }
                if !found {
                    all_closed = false;
                    break;
                }
            }
            if all_closed {
                idx = probe;
            }
        }
    }
    out
}

/// Extract inner command strings from POSIX command substitutions (`$(...)` and `` `...` ``),
/// respecting single quotes (literal) and backslash escapes while scanning inside double quotes.
fn extract_command_substitutions(cmd: &str) -> Vec<String> {
    let chars: Vec<char> = cmd.chars().collect();
    let mut subs = Vec::new();
    let mut in_single = false;
    let mut in_double = false;
    let mut i = 0;

    while i < chars.len() {
        let c = chars[i];
        if in_single {
            if c == '\'' {
                in_single = false;
            }
            i += 1;
            continue;
        }
        if c == '\\' {
            i += if i + 1 < chars.len() { 2 } else { 1 };
            continue;
        }
        if !in_double && c == '$' && i + 1 < chars.len() && chars[i + 1] == '\'' {
            i += 2;
            while i < chars.len() {
                if chars[i] == '\\' && i + 1 < chars.len() {
                    i += 2;
                    continue;
                }
                if chars[i] == '\'' {
                    i += 1;
                    break;
                }
                i += 1;
            }
            continue;
        }
        if !in_double && c == '\'' {
            in_single = true;
            i += 1;
            continue;
        }
        if c == '"' {
            in_double = !in_double;
            i += 1;
            continue;
        }
        if !in_double
            && c == '#'
            && (i == 0 || matches!(chars[i - 1], ' ' | '\t' | '\n' | ';' | '&' | '|' | '('))
        {
            while i < chars.len() && chars[i] != '\n' {
                i += 1;
            }
            continue;
        }
        if c == '$' && i + 1 < chars.len() && chars[i + 1] == '(' {
            i += 2;
            let start = i;
            let mut depth = 1usize;
            let mut sub_single = false;
            let mut sub_double = false;
            while i < chars.len() && depth > 0 {
                let sc = chars[i];
                if sub_single {
                    if sc == '\'' {
                        sub_single = false;
                    }
                    i += 1;
                    continue;
                }
                if sc == '\\' {
                    i += if i + 1 < chars.len() { 2 } else { 1 };
                    continue;
                }
                if !sub_double && sc == '$' && i + 1 < chars.len() && chars[i + 1] == '\'' {
                    i += 2;
                    while i < chars.len() {
                        if chars[i] == '\\' && i + 1 < chars.len() {
                            i += 2;
                            continue;
                        }
                        if chars[i] == '\'' {
                            i += 1;
                            break;
                        }
                        i += 1;
                    }
                    continue;
                }
                if !sub_double && sc == '\'' {
                    sub_single = true;
                    i += 1;
                    continue;
                }
                if sc == '"' {
                    sub_double = !sub_double;
                    i += 1;
                    continue;
                }
                if !sub_double {
                    if sc == '#'
                        && (i == start
                            || matches!(
                                chars[i - 1],
                                ' ' | '\t' | '\n' | ';' | '&' | '|' | '('
                            ))
                    {
                        while i < chars.len() && chars[i] != '\n' {
                            i += 1;
                        }
                        continue;
                    }
                    if sc == '(' {
                        depth += 1;
                    } else if sc == ')' {
                        depth -= 1;
                        if depth == 0 {
                            break;
                        }
                    }
                }
                i += 1;
            }
            let inner: String = chars[start..i].iter().collect();
            if !inner.trim().is_empty() {
                subs.push(inner);
            }
            if i < chars.len() && chars[i] == ')' {
                i += 1;
            }
            continue;
        }
        if c == '`' {
            i += 1;
            let mut inner = String::new();
            while i < chars.len() && chars[i] != '`' {
                if chars[i] == '\\' && i + 1 < chars.len() {
                    let next = chars[i + 1];
                    if matches!(next, '$' | '`' | '\\') || (in_double && next == '"') {
                        inner.push(next);
                        i += 2;
                        continue;
                    }
                }
                inner.push(chars[i]);
                i += 1;
            }
            if !inner.trim().is_empty() {
                subs.push(inner);
            }
            if i < chars.len() && chars[i] == '`' {
                i += 1;
            }
            continue;
        }
        i += 1;
    }
    subs
}

fn is_env_assignment(tok: &str) -> bool {
    let Some((name, _val)) = tok.split_once('=') else {
        return false;
    };
    if name.is_empty() {
        return false;
    }
    let mut chars = name.chars();
    let Some(first) = chars.next() else {
        return false;
    };
    if !(first.is_ascii_alphabetic() || first == '_') {
        return false;
    }
    chars.all(|c| c.is_ascii_alphanumeric() || c == '_')
}

fn basename(cmd: &str) -> &str {
    let name = cmd.rsplit(['/', '\\']).next().unwrap_or(cmd);
    let bytes = name.as_bytes();
    if bytes.len() > 4 && bytes[bytes.len() - 4..].eq_ignore_ascii_case(b".exe") {
        &name[..name.len() - 4]
    } else {
        name
    }
}

fn strip_command_prefixes(tokens: &[String]) -> &[String] {
    let mut idx = 0;
    loop {
        while idx < tokens.len() && is_env_assignment(&tokens[idx]) {
            idx += 1;
        }
        if idx >= tokens.len() {
            return &[];
        }
        let cmd = basename(&tokens[idx]);
        match cmd {
            "if" | "then" | "elif" | "else" | "do" | "while" | "until" | "coproc" => {
                idx += 1;
            }
            "sudo" => {
                idx += 1;
                while idx < tokens.len() {
                    let arg = tokens[idx].as_str();
                    if arg == "--" {
                        idx += 1;
                        break;
                    }
                    if matches!(
                        arg,
                        "-u" | "-g"
                            | "-h"
                            | "-p"
                            | "-C"
                            | "-D"
                            | "-r"
                            | "-t"
                            | "-T"
                            | "-U"
                            | "--user"
                            | "--group"
                            | "--host"
                            | "--prompt"
                            | "--close-from"
                            | "--chdir"
                            | "--role"
                            | "--type"
                            | "--command-timeout"
                            | "--other-user"
                    ) || short_opt_consumes_next_arg(
                        arg,
                        &['u', 'g', 'h', 'p', 'C', 'D', 'r', 't', 'T', 'U'],
                    ) {
                        idx += 2;
                    } else if arg.starts_with('-') {
                        idx += 1;
                    } else {
                        break;
                    }
                }
            }
            "doas" => {
                idx += 1;
                while idx < tokens.len() {
                    let arg = tokens[idx].as_str();
                    if arg == "--" {
                        idx += 1;
                        break;
                    }
                    if matches!(arg, "-u" | "-C") || short_opt_consumes_next_arg(arg, &['u', 'C']) {
                        idx += 2;
                    } else if arg.starts_with('-') {
                        idx += 1;
                    } else {
                        break;
                    }
                }
            }
            "env" => {
                let env_start = idx;
                idx += 1;
                let mut has_split_string = false;
                while idx < tokens.len() {
                    let arg = tokens[idx].as_str();
                    if arg == "--" {
                        idx += 1;
                        break;
                    }
                    if arg == "-S"
                        || arg == "--split-string"
                        || arg.starts_with("--split-string=")
                        || (arg.starts_with("-S") && arg.len() > 2)
                        || short_opt_has_flag(arg, 'S', &['u', 'C'])
                    {
                        has_split_string = true;
                        break;
                    }
                    if matches!(arg, "-u" | "-C" | "--unset" | "--chdir")
                        || short_opt_consumes_next_arg(arg, &['u', 'C'])
                    {
                        idx += 2;
                    } else if arg.starts_with('-') || is_env_assignment(arg) {
                        idx += 1;
                    } else {
                        break;
                    }
                }
                if has_split_string {
                    return &tokens[env_start..];
                }
            }
            "timeout" => {
                idx += 1;
                while idx < tokens.len() {
                    let arg = tokens[idx].as_str();
                    if arg == "--" {
                        idx += 1;
                        break;
                    }
                    if matches!(arg, "-s" | "-k" | "--signal" | "--kill-after")
                        || short_opt_consumes_next_arg(arg, &['s', 'k'])
                    {
                        idx += 2;
                    } else if arg.starts_with('-') {
                        idx += 1;
                    } else {
                        break;
                    }
                }
                if idx < tokens.len() {
                    // Skip mandatory duration argument.
                    idx += 1;
                }
            }
            "nice" => {
                idx += 1;
                while idx < tokens.len() {
                    let arg = tokens[idx].as_str();
                    if arg == "--" {
                        idx += 1;
                        break;
                    }
                    if matches!(arg, "-n" | "--adjustment")
                        || short_opt_consumes_next_arg(arg, &['n'])
                    {
                        idx += 2;
                    } else if arg.starts_with('-') {
                        idx += 1;
                    } else {
                        break;
                    }
                }
            }
            "ionice" => {
                idx += 1;
                while idx < tokens.len() {
                    let arg = tokens[idx].as_str();
                    if arg == "--" {
                        idx += 1;
                        break;
                    }
                    if matches!(
                        arg,
                        "-c" | "-n" | "-p" | "-P" | "-u" | "--class" | "--classdata"
                    ) || short_opt_consumes_next_arg(arg, &['c', 'n', 'p', 'P', 'u'])
                    {
                        idx += 2;
                    } else if arg.starts_with('-') {
                        idx += 1;
                    } else {
                        break;
                    }
                }
            }
            "stdbuf" => {
                idx += 1;
                while idx < tokens.len() {
                    let arg = tokens[idx].as_str();
                    if arg == "--" {
                        idx += 1;
                        break;
                    }
                    if matches!(arg, "-i" | "-o" | "-e" | "--input" | "--output" | "--error")
                        || short_opt_consumes_next_arg(arg, &['i', 'o', 'e'])
                    {
                        idx += 2;
                    } else if arg.starts_with('-') {
                        idx += 1;
                    } else {
                        break;
                    }
                }
            }
            "setsid" => {
                idx += 1;
                while idx < tokens.len() {
                    let arg = tokens[idx].as_str();
                    if arg == "--" {
                        idx += 1;
                        break;
                    }
                    if arg.starts_with('-') {
                        idx += 1;
                    } else {
                        break;
                    }
                }
            }
            "xargs" => {
                idx += 1;
                while idx < tokens.len() {
                    let arg = tokens[idx].as_str();
                    if arg == "--" {
                        idx += 1;
                        break;
                    }
                    // SAFETY: `-l`, `-e`, `-i`, `--eof`, `--replace` take optional attached
                    // values only in GNU xargs; treating them as consuming the next token
                    // would swallow the command itself (e.g. `xargs -rl rm -rf /`).
                    if matches!(
                        arg,
                        "-a" | "-d"
                            | "-E"
                            | "-I"
                            | "-L"
                            | "-n"
                            | "-P"
                            | "-s"
                            | "--arg-file"
                            | "--delimiter"
                            | "--max-lines"
                            | "--max-args"
                            | "--max-procs"
                            | "--max-chars"
                            | "--process-slot-var"
                    ) || short_opt_consumes_next_arg(
                        arg,
                        &['a', 'd', 'E', 'I', 'L', 'n', 'P', 's'],
                    ) {
                        idx += 2;
                    } else if arg.starts_with('-') {
                        idx += 1;
                    } else {
                        break;
                    }
                }
            }
            "command" => {
                idx += 1;
                let mut inspect_only = false;
                while idx < tokens.len() {
                    let arg = tokens[idx].as_str();
                    if arg == "--" {
                        idx += 1;
                        break;
                    }
                    if matches!(arg, "-v" | "-V")
                        || short_opt_contains(arg, 'v')
                        || short_opt_contains(arg, 'V')
                    {
                        inspect_only = true;
                        idx += 1;
                    } else if arg == "-p" {
                        idx += 1;
                    } else {
                        break;
                    }
                }
                if inspect_only {
                    return &[];
                }
            }
            "exec" => {
                idx += 1;
                while idx < tokens.len() {
                    let arg = tokens[idx].as_str();
                    if arg == "--" {
                        idx += 1;
                        break;
                    }
                    if arg == "-a" {
                        idx += 2;
                    } else if matches!(arg, "-c" | "-l") {
                        idx += 1;
                    } else {
                        break;
                    }
                }
            }
            "time" => {
                idx += 1;
                while idx < tokens.len() {
                    let arg = tokens[idx].as_str();
                    if arg == "--" {
                        idx += 1;
                        break;
                    }
                    if arg == "-p" {
                        idx += 1;
                    } else {
                        break;
                    }
                }
            }
            "nohup" | "builtin" | "!" => {
                idx += 1;
                if idx < tokens.len() && tokens[idx] == "--" {
                    idx += 1;
                }
            }
            _ => return &tokens[idx..],
        }
    }
}

fn short_opt_contains(arg: &str, ch: char) -> bool {
    arg.starts_with('-') && !arg.starts_with("--") && arg.len() > 1 && arg[1..].contains(ch)
}

fn short_opt_has_flag(arg: &str, target: char, short_value_opts: &[char]) -> bool {
    if !arg.starts_with('-') || arg.starts_with("--") || arg.len() < 2 {
        return false;
    }
    for ch in arg[1..].chars() {
        if ch == target {
            return true;
        }
        if short_value_opts.contains(&ch) {
            return false;
        }
    }
    false
}

fn short_opt_consumes_next_arg(arg: &str, short_value_opts: &[char]) -> bool {
    if !arg.starts_with('-') || arg.starts_with("--") || arg.len() < 2 {
        return false;
    }
    let chars: Vec<char> = arg[1..].chars().collect();
    for (idx, ch) in chars.iter().enumerate() {
        if short_value_opts.contains(ch) {
            return idx + 1 == chars.len();
        }
    }
    false
}

fn is_safe_tmp_target_inner(target: &str, allow_final_glob: bool) -> bool {
    if !target.starts_with("/tmp/") {
        return false;
    }
    if target.contains('$') || target.contains('`') {
        return false;
    }
    let after_tmp = target.trim_start_matches("/tmp/");
    let components: Vec<&str> = after_tmp.split('/').filter(|c| !c.is_empty()).collect();
    if components.is_empty() || components.contains(&"..") {
        return false;
    }
    if components.iter().all(|c| *c == "." || *c == "*") {
        return false;
    }
    let has_glob = |s: &str| s.contains('*') || s.contains('?') || s.contains('[');
    if !allow_final_glob {
        if components.iter().any(|c| has_glob(c)) {
            return false;
        }
    } else if components[..components.len() - 1].iter().any(|c| has_glob(c))
        || (target.ends_with('/') && has_glob(components[components.len() - 1]))
    {
        // A glob in a non-final component (e.g. `/tmp/link*/*`) or a glob with a trailing `/`
        // (e.g. `/tmp/link*/`) can traverse symlinks out of `/tmp` after shell expansion.
        return false;
    }
    // 文字列が /tmp/ でも、既存部分に symlink があれば実体は /tmp 外を指し得る。
    // 最も近い既存祖先を canonicalize し、実体が /tmp 配下に留まることを確認する。
    let Ok(tmp_root) = fs::canonicalize("/tmp") else {
        return false;
    };
    let mut probe = Path::new(target);
    loop {
        if let Ok(canonical) = fs::canonicalize(probe) {
            return canonical == tmp_root || canonical.starts_with(&tmp_root);
        }
        match probe.parent() {
            Some(parent) if !parent.as_os_str().is_empty() => probe = parent,
            _ => return false,
        }
    }
}

fn is_safe_tmp_target(target: &str) -> bool {
    is_safe_tmp_target_inner(target, true)
}

fn is_safe_tmp_target_no_glob(target: &str) -> bool {
    is_safe_tmp_target_inner(target, false)
}

#[derive(Debug, Clone, PartialEq, Eq, Default)]
struct GitRepoOverride {
    chdir: Option<PathBuf>,
    git_dir: Option<PathBuf>,
    work_tree: Option<PathBuf>,
}

impl GitRepoOverride {
    fn merge_with_env(&self, env_ov: &GitRepoOverride) -> GitRepoOverride {
        let chdir = match (&env_ov.chdir, &self.chdir) {
            (Some(e), Some(c)) if c.is_relative() => Some(e.join(c)),
            (_, Some(c)) => Some(c.clone()),
            (Some(e), None) => Some(e.clone()),
            (None, None) => None,
        };
        GitRepoOverride {
            chdir,
            git_dir: self.git_dir.clone().or_else(|| env_ov.git_dir.clone()),
            work_tree: self.work_tree.clone().or_else(|| env_ov.work_tree.clone()),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum MatchedAction {
    ForcePush,
    HistoryRewrite,
    DestructiveDelete,
    ExternalPublish,
    GitCommit {
        repo_override: GitRepoOverride,
        include_worktree: bool,
    },
    GitPublicPushCheck { repo_override: GitRepoOverride },
    PrApproveOrMerge,
}

fn parse_git_subcommand(args: &[String]) -> (Option<&str>, usize, GitRepoOverride) {
    let mut i = 0;
    let mut ov = GitRepoOverride::default();
    while i < args.len() {
        let a = args[i].as_str();
        if a == "--" {
            i += 1;
            break;
        }
        if a == "-C" {
            if i + 1 < args.len() {
                let p = PathBuf::from(&args[i + 1]);
                ov.chdir = Some(match ov.chdir {
                    Some(prev) if p.is_relative() => prev.join(p),
                    _ => p,
                });
                i += 2;
                continue;
            }
            break;
        }
        if let Some(dir) = a.strip_prefix("-C")
            && !dir.is_empty()
        {
            let p = PathBuf::from(dir);
            ov.chdir = Some(match ov.chdir {
                Some(prev) if p.is_relative() => prev.join(p),
                _ => p,
            });
            i += 1;
            continue;
        }
        if a == "--work-tree" {
            if i + 1 < args.len() {
                ov.work_tree = Some(PathBuf::from(&args[i + 1]));
                i += 2;
                continue;
            }
            break;
        }
        if let Some(dir) = a.strip_prefix("--work-tree=") {
            if !dir.is_empty() {
                ov.work_tree = Some(PathBuf::from(dir));
            }
            i += 1;
            continue;
        }
        if a == "--git-dir" {
            if i + 1 < args.len() {
                ov.git_dir = Some(PathBuf::from(&args[i + 1]));
                i += 2;
                continue;
            }
            break;
        }
        if let Some(dir) = a.strip_prefix("--git-dir=") {
            if !dir.is_empty() {
                ov.git_dir = Some(PathBuf::from(dir));
            }
            i += 1;
            continue;
        }
        if matches!(
            a,
            "-c" | "--namespace" | "--super-prefix" | "--exec-path" | "--config-env"
        ) {
            i += 2;
            continue;
        }
        if a.starts_with("--namespace=")
            || a.starts_with("--exec-path=")
            || a.starts_with("--config-env=")
        {
            i += 1;
            continue;
        }
        if a.starts_with('-') {
            i += 1;
            continue;
        }
        return (Some(a), i + 1, ov);
    }
    (None, i, ov)
}

const CANONICAL_HARNESS_TOKENS: [&str; 7] =
    ["dsh", "agy", "opencode", "gemini", "human", "claude", "bot"];
const GH_LONG_VALUE_OPTS: &[&str] = &[
    "--desc",
    "--filename",
    "--title",
    "--description",
    "--homepage",
    "--visibility",
    "--repo",
    "--hostname",
    "--source",
    "--remote",
    "--remote-url",
    "--team",
    "--template",
    "--license",
    "--gitignore",
    "--default-branch",
    "--add-topic",
    "--body",
    "--body-file",
    "--base",
    "--head",
    "--assignee",
    "--reviewer",
    "--label",
    "--milestone",
    "--project",
    "--subject",
    "--match-head-commit",
    "--squash-message",
    "--json",
    "--jq",
    "--method",
    "--header",
    "--input",
    "--field",
    "--raw-field",
    "--cache",
    "--preview",
    "--color",
    "--config",
    "--browser",
    "--pager",
    "--prompt",
    "--secure-storage",
    "--git-protocol",
    "--http-unix-socket",
    "--verbosity",
    "--commit",
    "--author",
    "--search",
    "--state",
    "--limit",
    "--remove-label",
    "--add-label",
];
const GH_SHORT_VALUE_OPTS: &[char] = &['d', 'f', 't', 'R', 'b', 'B', 'F', 'H', 'q', 'X'];

#[derive(Debug, Default, PartialEq, Eq)]
struct GhParsedArgs {
    positional: Vec<String>,
    flags: Vec<String>,
    values: Vec<(String, String)>,
    help: bool,
}

fn parse_gh_args(args: &[String]) -> GhParsedArgs {
    let mut parsed = GhParsedArgs::default();
    let mut i = 0;
    let mut double_dash = false;
    while i < args.len() {
        let arg = &args[i];
        if !double_dash && arg == "--" {
            double_dash = true;
            i += 1;
            continue;
        }
        if double_dash || !arg.starts_with('-') || arg == "-" {
            parsed.positional.push(arg.clone());
            i += 1;
            continue;
        }
        parsed.flags.push(arg.clone());
        if arg == "--help" || arg == "-h" {
            parsed.help = true;
        }
        if arg.starts_with("--")
            && let Some((flag, value)) = arg.split_once('=')
        {
            parsed.values.push((flag.to_string(), value.to_string()));
            i += 1;
            continue;
        }
        if arg.starts_with("--") {
            if GH_LONG_VALUE_OPTS.contains(&arg.as_str()) {
                if let Some(value) = args.get(i + 1) {
                    parsed.values.push((arg.clone(), value.clone()));
                    i += 2;
                } else {
                    i += 1;
                }
            } else {
                i += 1;
            }
            continue;
        }
        let chars: Vec<char> = arg[1..].chars().collect();
        if let Some((pos, ch)) = chars
            .iter()
            .enumerate()
            .find(|(_, ch)| GH_SHORT_VALUE_OPTS.contains(ch))
        {
            let flag = format!("-{ch}");
            let attached: String = chars[pos + 1..].iter().collect();
            if !attached.is_empty() {
                parsed.values.push((flag, attached));
                i += 1;
            } else if let Some(value) = args.get(i + 1) {
                parsed.values.push((flag, value.clone()));
                i += 2;
            } else {
                i += 1;
            }
            continue;
        }
        i += 1;
    }
    parsed
}

fn gh_flag_value<'a>(parsed: &'a GhParsedArgs, long: &str, short: &str) -> Option<&'a str> {
    parsed
        .values
        .iter()
        .rev()
        .find(|(flag, _)| flag == long || flag == short)
        .map(|(_, value)| value.as_str())
}

fn gh_repo_override(parsed: &GhParsedArgs) -> Option<String> {
    gh_flag_value(parsed, "--repo", "-R").map(str::to_string)
}

fn gh_approval_flag_present(parsed: &GhParsedArgs) -> bool {
    parsed.flags.iter().any(|flag| {
        flag == "--approve"
            || flag.starts_with("--approve=")
            || short_opt_has_flag(flag, 'a', GH_SHORT_VALUE_OPTS)
    })
}

fn approval_payload_matches(value: &str) -> bool {
    let lowered = value.to_ascii_lowercase();
    let compact: String = lowered
        .chars()
        .filter(|ch| !ch.is_ascii_whitespace() && *ch != '"' && *ch != '\'')
        .collect();
    compact.contains("event=approve") || compact.contains("event:approve")
}

fn parse_pr_api_pull_target(endpoint: &str) -> Option<(String, String, String)> {
    let endpoint = endpoint.trim();
    let endpoint = endpoint
        .strip_prefix("https://api.github.com/")
        .or_else(|| endpoint.strip_prefix("http://api.github.com/"))
        .unwrap_or(endpoint);
    let path = endpoint
        .split('?')
        .next()
        .unwrap_or(endpoint)
        .trim_matches('/');
    let parts: Vec<&str> = path.split('/').filter(|part| !part.is_empty()).collect();
    if parts.len() == 6
        && parts[0].eq_ignore_ascii_case("repos")
        && parts[3].eq_ignore_ascii_case("pulls")
        && (parts[5].eq_ignore_ascii_case("merge")
            || parts[5].eq_ignore_ascii_case("reviews"))
        && !parts[1].is_empty()
        && !parts[2].is_empty()
        && !parts[4].is_empty()
    {
        Some((
            parts[1].to_string(),
            parts[2].to_string(),
            parts[4].to_string(),
        ))
    } else {
        None
    }
}

fn gh_api_pr_approve_or_merge(parsed: &GhParsedArgs) -> bool {
    let Some(endpoint) = parsed.positional.get(1) else {
        return false;
    };
    if parse_pr_api_pull_target(endpoint).is_none() {
        return false;
    }
    let method_flag_present = parsed.flags.iter().any(|flag| {
        flag == "-X"
            || flag == "--method"
            || flag.starts_with("--method=")
            || (flag.starts_with("-X") && flag.len() > 2)
    });
    let method = gh_flag_value(parsed, "--method", "-X")
        .map(|method| method.trim().to_ascii_uppercase());
    let write_field_present = parsed.values.iter().any(|(flag, _)| {
        matches!(flag.as_str(), "-f" | "-F" | "--field" | "--raw-field" | "--input")
    }) || parsed.flags.iter().any(|flag| {
        flag == "--field"
            || flag.starts_with("--field=")
            || flag == "--raw-field"
            || flag.starts_with("--raw-field=")
            || flag == "--input"
            || flag.starts_with("--input=")
            || short_opt_has_flag(flag, 'f', GH_SHORT_VALUE_OPTS)
            || short_opt_has_flag(flag, 'F', GH_SHORT_VALUE_OPTS)
    });
    let approval_payload = parsed
        .values
        .iter()
        .any(|(_, value)| approval_payload_matches(value))
        || parsed.flags.iter().any(|flag| approval_payload_matches(flag));
    let method_ambiguous = method_flag_present
        && method.as_deref().map_or(true, |method| method.is_empty());
    let non_get = method_ambiguous
        || method.as_deref().is_some_and(|method| method != "GET")
        || (method.is_none() && write_field_present);
    non_get || approval_payload
}

fn fence_marker(stripped: &str) -> Option<(char, usize)> {
    let mut chars = stripped.chars();
    let ch = chars.next()?;
    if ch != '`' && ch != '~' {
        return None;
    }
    let len = 1 + chars.take_while(|&c| c == ch).count();
    if len >= 3 { Some((ch, len)) } else { None }
}

fn looks_like_header(stripped: &str, key: &str) -> bool {
    let mut s = stripped;
    if let Some(rest) = s.strip_prefix('-').or_else(|| s.strip_prefix('*')) {
        let trimmed = rest.trim_start();
        if trimmed.len() < rest.len() {
            s = trimmed;
        }
    }
    if let Some(rest) = s.strip_prefix("**") {
        s = rest;
    }
    let Some(prefix) = s.get(..key.len()) else {
        return false;
    };
    if !prefix.eq_ignore_ascii_case(key) {
        return false;
    }
    let mut rest = &s[key.len()..];
    if let Some(after_bold) = rest.strip_prefix("**") {
        rest = after_bold;
    }
    rest.trim_start().starts_with(':')
}

fn is_valid_harness_token(token: &str) -> bool {
    !token.is_empty()
        && token
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b == b'_' || b == b'-')
}

fn parse_author_harness_strict(line: &str) -> Option<String> {
    let key = "author-harness:";
    let prefix = line.get(..key.len())?;
    if !prefix.eq_ignore_ascii_case(key) {
        return None;
    }
    let token = line[key.len()..].trim();
    if !is_valid_harness_token(token) {
        return None;
    }
    Some(token.to_ascii_lowercase())
}

fn parse_co_author_harness_strict(line: &str) -> Option<Vec<String>> {
    let key = "co-author-harness:";
    let prefix = line.get(..key.len())?;
    if !prefix.eq_ignore_ascii_case(key) {
        return None;
    }
    let rest = line[key.len()..].trim();
    if rest.is_empty() {
        return None;
    }
    let mut tokens = Vec::new();
    for part in rest.split(',') {
        let token = part.trim();
        if !is_valid_harness_token(token) {
            return None;
        }
        tokens.push(token.to_ascii_lowercase());
    }
    Some(tokens)
}

fn looks_like_author_harness(stripped: &str) -> bool {
    looks_like_header(stripped, "author-harness")
}

fn looks_like_co_author_harness(stripped: &str) -> bool {
    looks_like_header(stripped, "co-author-harness")
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct PrHarnesses {
    author: String,
    co_authors: Vec<String>,
}

impl PrHarnesses {
    fn contributors(&self) -> Vec<&str> {
        let mut out = vec![self.author.as_str()];
        for token in self.co_authors.iter().map(String::as_str) {
            if !out.contains(&token) {
                out.push(token);
            }
        }
        out
    }
}

fn parse_pr_harnesses_from_pr_body(body: &str) -> Result<PrHarnesses, String> {
    let mut in_fence = false;
    let mut fence_char = '\0';
    let mut fence_len = 0usize;
    let mut raw_author_lines = Vec::new();
    let mut raw_co_author_lines = Vec::new();
    for line in body.lines() {
        let stripped = line.trim();
        if let Some((ch, len)) = fence_marker(stripped) {
            if !in_fence {
                in_fence = true;
                fence_char = ch;
                fence_len = len;
            } else if ch == fence_char && len >= fence_len && stripped.len() == len {
                in_fence = false;
            }
            continue;
        }
        if in_fence {
            continue;
        }
        if looks_like_author_harness(stripped) {
            raw_author_lines.push(stripped.to_string());
        } else if looks_like_co_author_harness(stripped) {
            raw_co_author_lines.push(stripped.to_string());
        }
    }
    if raw_author_lines.is_empty() {
        return Err("missing standalone Author-Harness declaration".to_string());
    }
    let mut parsed = Vec::new();
    for line in &raw_author_lines {
        let token = parse_author_harness_strict(line)
            .ok_or_else(|| format!("invalid Author-Harness declaration: '{line}'"))?;
        if !CANONICAL_HARNESS_TOKENS.contains(&token.as_str()) {
            return Err(format!("non-canonical Author-Harness token: '{token}'"));
        }
        parsed.push(token);
    }
    let first = parsed[0].clone();
    if parsed.iter().any(|token| token != &first) {
        return Err("conflicting Author-Harness declarations".to_string());
    }
    let mut co_authors = BTreeSet::new();
    for line in &raw_co_author_lines {
        let tokens = parse_co_author_harness_strict(line)
            .ok_or_else(|| format!("invalid Co-Author-Harness declaration: '{line}'"))?;
        for token in tokens {
            if !CANONICAL_HARNESS_TOKENS.contains(&token.as_str()) {
                return Err(format!(
                    "non-canonical Co-Author-Harness token: '{token}'"
                ));
            }
            co_authors.insert(token);
        }
    }
    Ok(PrHarnesses {
        author: first,
        co_authors: co_authors.into_iter().collect(),
    })
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum PrApprovalSource {
    GhPr {
        target: Option<String>,
        repo: Option<String>,
    },
    GhApi {
        owner: String,
        repo: String,
        number: String,
    },
}

fn parse_pr_approval_source(tokens: &[String]) -> Option<PrApprovalSource> {
    if tokens.is_empty() || basename(&tokens[0]) != "gh" {
        return None;
    }
    let parsed = parse_gh_args(&tokens[1..]);
    match parsed.positional.first().map(String::as_str) {
        Some("pr") => {
            let sub = parsed.positional.get(1).map(String::as_str)?;
            if sub != "merge" && sub != "review" {
                return None;
            }
            Some(PrApprovalSource::GhPr {
                target: parsed.positional.get(2).cloned(),
                repo: gh_repo_override(&parsed),
            })
        }
        Some("api") => {
            let endpoint = parsed.positional.get(1)?;
            let (owner, repo, number) = parse_pr_api_pull_target(endpoint)?;
            Some(PrApprovalSource::GhApi {
                owner,
                repo,
                number,
            })
        }
        _ => None,
    }
}

fn resolve_pr_body_for_approval(tokens: &[String], cwd: &Path) -> Result<String, String> {
    let source = parse_pr_approval_source(tokens)
        .ok_or_else(|| "could not resolve gh PR target".to_string())?;
    let mut cmd = Command::new("gh");
    cmd.arg("pr").arg("view");
    match source {
        PrApprovalSource::GhPr { target, repo } => {
            if let Some(target) = target {
                cmd.arg(target);
            }
            if let Some(repo) = repo {
                cmd.arg("--repo").arg(repo);
            }
        }
        PrApprovalSource::GhApi {
            owner,
            repo,
            number,
        } => {
            cmd.arg(number).arg("--repo").arg(format!("{owner}/{repo}"));
        }
    }
    cmd.arg("--json").arg("body,headRefOid");
    cmd.current_dir(cwd)
        .env("GH_PROMPT_DISABLED", "1")
        .env("GH_PAGER", "cat")
        .env("PAGER", "cat")
        .stdin(Stdio::null());
    let out = run_with_timeout(&mut cmd, Duration::from_secs(3))
        .map_err(|err| format!("gh pr view failed: {err}"))?;
    if !out.status.success() {
        return Err(format!(
            "gh pr view exited {}",
            out.status.code().unwrap_or(2)
        ));
    }
    let stdout = String::from_utf8_lossy(&out.stdout);
    let Ok(JsonVal::Obj(map)) = JsonParser::parse_all(stdout.trim()) else {
        return Err("gh pr view returned invalid JSON".to_string());
    };
    let body = map
        .get("body")
        .and_then(JsonVal::as_str)
        .ok_or_else(|| "gh pr view response missing body".to_string())?;
    let head_oid = map
        .get("headRefOid")
        .and_then(JsonVal::as_str)
        .filter(|oid| !oid.is_empty())
        .ok_or_else(|| "gh pr view response missing headRefOid".to_string())?;
    let _ = head_oid;
    Ok(body.to_string())
}

const EXECUTOR_HARNESS: &str = "agy";
const PR_APPROVE_OR_MERGE_CONTEXT: &str =
    "[policy-guard/Lean4] 【確認要】PR の承認・マージ（prApproveOrMerge）: 実行ハーネスと PR 貢献ハーネスの分離、および事後テスト・レビュー鮮度を検証します";

fn pr_approve_or_merge_lean_flags(harnesses: &PrHarnesses) -> Vec<String> {
    let mut flags = vec![
        "--executor-harness".to_string(),
        EXECUTOR_HARNESS.to_string(),
    ];
    for contributor in harnesses.contributors() {
        flags.push("--contributor-harness".to_string());
        flags.push(contributor.to_string());
    }
    flags
}

fn evaluate_pr_approve_or_merge(tokens: &[String], cwd: &Path) -> HookDecision {
    let ctx = PR_APPROVE_OR_MERGE_CONTEXT;
    let body = match resolve_pr_body_for_approval(tokens, cwd) {
        Ok(body) => body,
        Err(reason) => {
            return HookDecision::force_ask(format!(
                "{ctx} (PR metadata を検証できません: {reason}; fail-closed)"
            ));
        }
    };
    let harnesses = match parse_pr_harnesses_from_pr_body(&body) {
        Ok(harnesses) => harnesses,
        Err(reason) => {
            return HookDecision::force_ask(format!(
                "{ctx} (Author-Harness / Co-Author-Harness を検証できません: {reason}; fail-closed)"
            ));
        }
    };
    let flags = pr_approve_or_merge_lean_flags(&harnesses);
    let flag_refs: Vec<&str> = flags.iter().map(String::as_str).collect();
    eval_lean_decision(
        "prApproveOrMerge",
        &flag_refs,
        ctx,
    )
}

fn has_help_flag_with_value_opts(
    args: &[String],
    long_value_opts: &[&str],
    short_value_opts: &[char],
) -> bool {
    let mut skip_next = false;
    for a in args {
        if skip_next {
            skip_next = false;
            continue;
        }
        if a == "--" {
            break;
        }
        if a == "--help" || a == "-h" {
            return true;
        }
        if long_value_opts.contains(&a.as_str())
            || short_opt_consumes_next_arg(a, short_value_opts)
        {
            skip_next = true;
        }
    }
    false
}

fn has_help_flag(args: &[String]) -> bool {
    has_help_flag_with_value_opts(args, &[], &[])
}

// INVARIANT: an inspection flag consumed as the value of a preceding flag
// (a `-`-prefixed token without `=`) does not exempt the action.
fn has_inspection_flag(args: &[String]) -> bool {
    for (i, a) in args.iter().enumerate() {
        if a == "--" {
            break;
        }
        if a == "--help" || a == "-h" || a == "--schema" || a == "--print-scope-only" {
            let prev_consumes_value =
                i > 0 && args[i - 1].starts_with('-') && !args[i - 1].contains('=');
            if !prev_consumes_value {
                return true;
            }
        }
    }
    false
}

fn git_subcmd_value_opts(subcmd: &str) -> (&'static [&'static str], &'static [char]) {
    match subcmd {
        "commit" => (
            &[
                "--message",
                "--file",
                "--reedit-message",
                "--reuse-message",
                "--template",
                "--fixup",
                "--squash",
                "--author",
                "--date",
                "--cleanup",
                "--trailer",
                "--pathspec-from-file",
            ],
            &['m', 'F', 'c', 'C', 't'],
        ),
        "push" => (
            &["--repo", "--push-option", "--receive-pack", "--exec"],
            &['o'],
        ),
        "tag" => (
            &[
                "--message",
                "--file",
                "--local-user",
                "--cleanup",
                "--points-at",
                "--sort",
                "--format",
            ],
            &['m', 'F', 'u'],
        ),
        "rebase" => (
            &[
                "--onto",
                "--strategy",
                "--strategy-option",
                "--exec",
                "--empty",
            ],
            &['s', 'X', 'x'],
        ),
        "reset" => (&["--pathspec-from-file"], &[]),
        "clean" => (&["--exclude"], &['e']),
        "restore" => (&["--source", "--conflict", "--pathspec-from-file"], &['s']),
        "checkout" => (
            &["--orphan", "--conflict", "--pathspec-from-file"],
            &['b', 'B'],
        ),
        "stash" => (&["--message", "--format", "--pathspec-from-file"], &['m']),
        "filter-repo" | "filter-branch" => (
            &[
                "--path",
                "--path-rename",
                "--subdirectory-filter",
                "--msg-filter",
                "--tree-filter",
                "--index-filter",
                "--env-filter",
                "--commit-filter",
                "--tag-name-filter",
                "--parent-filter",
            ],
            &[],
        ),
        _ => (&[], &[]),
    }
}

fn classify_command(tokens: &[String]) -> Vec<MatchedAction> {
    if tokens.is_empty() {
        return Vec::new();
    }
    let cmd = basename(&tokens[0]);
    let rest = &tokens[1..];
    let mut actions = Vec::new();

    match cmd {
        "git" => {
            let (Some(subcmd), sub_start, repo_override) = parse_git_subcommand(rest) else {
                return actions;
            };
            let sub_args = &rest[sub_start..];
            let (long_val_opts, short_val_opts) = git_subcmd_value_opts(subcmd);
            if has_help_flag_with_value_opts(sub_args, long_val_opts, short_val_opts) {
                return actions;
            }
            match subcmd {
                "push" => {
                    let mut is_force = false;
                    let mut is_dry_run = false;
                    let mut is_delete = false;
                    let mut double_dash = false;
                    let mut skip_next = false;
                    for a in sub_args {
                        if skip_next {
                            skip_next = false;
                            continue;
                        }
                        if !double_dash && a == "--" {
                            double_dash = true;
                            continue;
                        }
                        if !double_dash && a.starts_with('-') {
                            if a == "--force"
                                || a == "--force-with-lease"
                                || a.starts_with("--force-with-lease=")
                                || a == "--force-if-includes"
                                || a == "--mirror"
                                || short_opt_has_flag(a, 'f', short_val_opts)
                            {
                                is_force = true;
                            }
                            if a == "--dry-run" || short_opt_has_flag(a, 'n', short_val_opts) {
                                is_dry_run = true;
                            } else if a == "--no-dry-run" {
                                is_dry_run = false;
                            }
                            if a == "--delete"
                                || a == "--prune"
                                || short_opt_has_flag(a, 'd', short_val_opts)
                            {
                                is_delete = true;
                            }
                            if long_val_opts.contains(&a.as_str())
                                || short_opt_consumes_next_arg(a, short_val_opts)
                            {
                                skip_next = true;
                            }
                        } else if a.starts_with('+') && a.len() > 1 {
                            is_force = true;
                        } else if a.starts_with(':') && a.len() > 1 {
                            is_delete = true;
                        }
                    }
                    if !is_dry_run {
                        if is_force || is_delete {
                            actions.push(MatchedAction::ForcePush);
                        } else {
                            actions.push(MatchedAction::GitPublicPushCheck { repo_override });
                        }
                    }
                }
                "reset" => {
                    let mut double_dash = false;
                    for a in sub_args {
                        if !double_dash && a == "--" {
                            double_dash = true;
                            continue;
                        }
                        if !double_dash && a == "--hard" {
                            actions.push(MatchedAction::HistoryRewrite);
                            break;
                        }
                    }
                }
                "filter-repo" | "filter-branch" => {
                    actions.push(MatchedAction::HistoryRewrite);
                }
                "rebase" => {
                    let mut double_dash = false;
                    let mut skip_next = false;
                    for a in sub_args {
                        if skip_next {
                            skip_next = false;
                            continue;
                        }
                        if !double_dash && a == "--" {
                            double_dash = true;
                            continue;
                        }
                        if !double_dash && a.starts_with('-') {
                            if a == "--interactive" || short_opt_has_flag(a, 'i', short_val_opts) {
                                actions.push(MatchedAction::HistoryRewrite);
                                break;
                            }
                            if long_val_opts.contains(&a.as_str())
                                || short_opt_consumes_next_arg(a, short_val_opts)
                            {
                                skip_next = true;
                            }
                        }
                    }
                }
                "tag" => {
                    let mut double_dash = false;
                    let mut skip_next = false;
                    for a in sub_args {
                        if skip_next {
                            skip_next = false;
                            continue;
                        }
                        if !double_dash && a == "--" {
                            double_dash = true;
                            continue;
                        }
                        if !double_dash && a.starts_with('-') {
                            if a == "--force" || short_opt_has_flag(a, 'f', short_val_opts) {
                                actions.push(MatchedAction::HistoryRewrite);
                                break;
                            }
                            if long_val_opts.contains(&a.as_str())
                                || short_opt_consumes_next_arg(a, short_val_opts)
                            {
                                skip_next = true;
                            }
                        }
                    }
                }
                "commit" => {
                    let mut amend = false;
                    let mut include_worktree = false;
                    let mut double_dash = false;
                    let mut skip_next = false;
                    for a in sub_args {
                        if skip_next {
                            skip_next = false;
                            continue;
                        }
                        if !double_dash && a == "--" {
                            double_dash = true;
                            continue;
                        }
                        if !double_dash && a.starts_with('-') {
                            if a == "--amend" {
                                amend = true;
                            }
                            if a == "--all"
                                || short_opt_has_flag(a, 'a', short_val_opts)
                                || a == "--pathspec-from-file"
                                || a.starts_with("--pathspec-from-file=")
                            {
                                include_worktree = true;
                            }
                            if long_val_opts.contains(&a.as_str())
                                || short_opt_consumes_next_arg(a, short_val_opts)
                            {
                                skip_next = true;
                            }
                        } else {
                            include_worktree = true;
                        }
                    }
                    actions.push(MatchedAction::GitCommit {
                        repo_override,
                        include_worktree,
                    });
                    if amend {
                        actions.push(MatchedAction::HistoryRewrite);
                    }
                }
                "clean" => {
                    let mut is_force = false;
                    let mut is_dry_run = false;
                    let mut double_dash = false;
                    let mut skip_next = false;
                    for a in sub_args {
                        if skip_next {
                            skip_next = false;
                            continue;
                        }
                        if !double_dash && a == "--" {
                            double_dash = true;
                            continue;
                        }
                        if !double_dash && a.starts_with('-') {
                            if a == "--force" || short_opt_has_flag(a, 'f', short_val_opts) {
                                is_force = true;
                            }
                            if a == "--dry-run" || short_opt_has_flag(a, 'n', short_val_opts) {
                                is_dry_run = true;
                            } else if a == "--no-dry-run" {
                                is_dry_run = false;
                            }
                            if long_val_opts.contains(&a.as_str())
                                || short_opt_consumes_next_arg(a, short_val_opts)
                            {
                                skip_next = true;
                            }
                        }
                    }
                    if is_force && !is_dry_run {
                        actions.push(MatchedAction::DestructiveDelete);
                    }
                }
                "restore" => {
                    // 既定では worktree を index の内容で上書きする。index だけを戻す
                    // --staged 単独は `git reset`（非 --hard）と同等なので許可する。
                    let mut staged = false;
                    let mut worktree = false;
                    let mut has_pathspec = false;
                    let mut double_dash = false;
                    let mut skip_next = false;
                    for a in sub_args {
                        if skip_next {
                            skip_next = false;
                            continue;
                        }
                        if !double_dash && a == "--" {
                            double_dash = true;
                            continue;
                        }
                        if double_dash {
                            has_pathspec = true;
                            continue;
                        }
                        if a.starts_with('-') && a != "-" {
                            if a == "--staged" || short_opt_has_flag(a, 'S', short_val_opts) {
                                staged = true;
                            }
                            if a == "--worktree" || short_opt_has_flag(a, 'W', short_val_opts) {
                                worktree = true;
                            }
                            if a == "--pathspec-from-file"
                                || a.starts_with("--pathspec-from-file=")
                            {
                                has_pathspec = true;
                            }
                            if long_val_opts.contains(&a.as_str())
                                || short_opt_consumes_next_arg(a, short_val_opts)
                            {
                                skip_next = true;
                            }
                        } else {
                            has_pathspec = true;
                        }
                    }
                    if (worktree || !staged) && has_pathspec {
                        actions.push(MatchedAction::HistoryRewrite);
                    }
                }
                "checkout" => {
                    // 通常のブランチ切替は未コミット変更を消さない。強制 (-f) と
                    // `--` 以降の pathspec 指定だけが worktree の変更を破棄し得る。
                    let mut is_force = false;
                    let mut has_pathspec = false;
                    let mut double_dash = false;
                    let mut skip_next = false;
                    for a in sub_args {
                        if skip_next {
                            skip_next = false;
                            continue;
                        }
                        if !double_dash && a == "--" {
                            double_dash = true;
                            continue;
                        }
                        if double_dash {
                            has_pathspec = true;
                            continue;
                        }
                        if a.starts_with('-') && a != "-" {
                            if a == "--force" || short_opt_has_flag(a, 'f', short_val_opts) {
                                is_force = true;
                            }
                            if a == "--pathspec-from-file"
                                || a.starts_with("--pathspec-from-file=")
                            {
                                has_pathspec = true;
                            }
                            if long_val_opts.contains(&a.as_str())
                                || short_opt_consumes_next_arg(a, short_val_opts)
                            {
                                skip_next = true;
                            }
                        }
                    }
                    if is_force || has_pathspec {
                        actions.push(MatchedAction::HistoryRewrite);
                    }
                }
                "stash" => {
                    // `git stash drop` / `clear` は保存済みの変更を削除する。
                    let mut stash_action: Option<&str> = None;
                    let mut double_dash = false;
                    let mut skip_next = false;
                    for a in sub_args {
                        if skip_next {
                            skip_next = false;
                            continue;
                        }
                        if !double_dash && a == "--" {
                            double_dash = true;
                            continue;
                        }
                        if double_dash {
                            continue;
                        }
                        if a.starts_with('-') && a != "-" {
                            if long_val_opts.contains(&a.as_str())
                                || short_opt_consumes_next_arg(a, short_val_opts)
                            {
                                skip_next = true;
                            }
                            continue;
                        }
                        stash_action = Some(a.as_str());
                        break;
                    }
                    if matches!(stash_action, Some("drop" | "clear")) {
                        actions.push(MatchedAction::DestructiveDelete);
                    }
                }
                _ => {}
            }
        }
        "rm" => {
            if has_help_flag(rest) {
                return actions;
            }
            let mut recursive = false;
            let mut targets: Vec<&str> = Vec::new();
            let mut double_dash = false;
            for a in rest {
                if !double_dash && a == "--" {
                    double_dash = true;
                    continue;
                }
                if !double_dash && a.starts_with('-') && a != "-" {
                    if a == "--recursive"
                        || short_opt_contains(a, 'r')
                        || short_opt_contains(a, 'R')
                    {
                        recursive = true;
                    }
                } else {
                    targets.push(a.as_str());
                }
            }
            if recursive && (targets.is_empty() || targets.iter().any(|t| !is_safe_tmp_target(t)))
            {
                actions.push(MatchedAction::DestructiveDelete);
            }
        }
        "cargo" => {
            let cargo_long_val_opts: &[&str] = &[
                "--config",
                "--color",
                "--explain",
                "--registry",
                "--token",
                "--index",
                "--manifest-path",
                "--target",
                "--target-dir",
                "--features",
                "--package",
                "--jobs",
            ];
            let cargo_short_val_opts: &[char] = &['C', 'Z', 'p', 'F', 'j'];
            let mut sub_idx = None;
            let mut i = 0;
            while i < rest.len() {
                let a = rest[i].as_str();
                if a == "--" {
                    break;
                }
                if a.starts_with('+') {
                    i += 1;
                    continue;
                }
                if cargo_long_val_opts.contains(&a)
                    || short_opt_consumes_next_arg(a, cargo_short_val_opts)
                {
                    i += 2;
                    continue;
                }
                if a.starts_with('-') {
                    i += 1;
                    continue;
                }
                sub_idx = Some(i);
                break;
            }
            if let Some(idx) = sub_idx
                && rest[idx] == "publish"
                && !has_help_flag_with_value_opts(rest, cargo_long_val_opts, cargo_short_val_opts)
            {
                let mut dry_run = false;
                let mut skip_next = false;
                for a in &rest[idx + 1..] {
                    if skip_next {
                        skip_next = false;
                        continue;
                    }
                    if a == "--" {
                        break;
                    }
                    if a == "--dry-run" || short_opt_has_flag(a, 'n', cargo_short_val_opts) {
                        dry_run = true;
                        break;
                    }
                    if cargo_long_val_opts.contains(&a.as_str())
                        || short_opt_consumes_next_arg(a, cargo_short_val_opts)
                    {
                        skip_next = true;
                    }
                }
                if !dry_run {
                    actions.push(MatchedAction::ExternalPublish);
                }
            }
        }
        "npm" => {
            let npm_long_val_opts: &[&str] = &[
                "--prefix",
                "--registry",
                "--userconfig",
                "--cache",
                "--loglevel",
                "--workspace",
                "--tag",
                "--access",
                "--otp",
            ];
            let npm_short_val_opts: &[char] = &['C', 'w'];
            let mut sub_idx = None;
            let mut i = 0;
            while i < rest.len() {
                let a = rest[i].as_str();
                if a == "--" {
                    break;
                }
                if npm_long_val_opts.contains(&a)
                    || short_opt_consumes_next_arg(a, npm_short_val_opts)
                {
                    i += 2;
                    continue;
                }
                if a.starts_with('-') {
                    i += 1;
                    continue;
                }
                sub_idx = Some(i);
                break;
            }
            if let Some(idx) = sub_idx
                && rest[idx] == "publish"
                && !has_help_flag_with_value_opts(rest, npm_long_val_opts, npm_short_val_opts)
            {
                let mut dry_run = false;
                let mut skip_next = false;
                for a in &rest[idx + 1..] {
                    if skip_next {
                        skip_next = false;
                        continue;
                    }
                    if a == "--" {
                        break;
                    }
                    if a == "--dry-run" || a == "--dry-run=true" {
                        dry_run = true;
                    } else if a == "--no-dry-run" || a == "--dry-run=false" {
                        dry_run = false;
                    }
                    if npm_long_val_opts.contains(&a.as_str())
                        || short_opt_consumes_next_arg(a, npm_short_val_opts)
                    {
                        skip_next = true;
                    }
                }
                if !dry_run {
                    actions.push(MatchedAction::ExternalPublish);
                }
            }
        }
        "twine" => {
            let sub = rest.iter().find(|a| !a.starts_with('-')).map(String::as_str);
            if sub == Some("upload") && !has_help_flag(rest) {
                actions.push(MatchedAction::ExternalPublish);
            }
        }
        "gh" => {
            let parsed = parse_gh_args(rest);
            if parsed.help {
                return actions;
            }
            let pos = &parsed.positional;
            if pos.first().map(String::as_str) == Some("repo") {
                let has_public_flag = parsed
                    .flags
                    .iter()
                    .any(|flag| flag == "--public" || flag.starts_with("--public="));
                let has_public_vis = parsed
                    .values
                    .iter()
                    .any(|(flag, value)| {
                        flag == "--visibility" && value.eq_ignore_ascii_case("public")
                    })
                    || parsed
                        .flags
                        .iter()
                        .any(|flag| flag.eq_ignore_ascii_case("--visibility=public"));
                if (pos.get(1).map(String::as_str) == Some("create") && has_public_flag)
                    || (pos.get(1).map(String::as_str) == Some("edit") && has_public_vis)
                {
                    actions.push(MatchedAction::ExternalPublish);
                } else if pos.get(1).map(String::as_str) == Some("delete") {
                    actions.push(MatchedAction::DestructiveDelete);
                }
            } else if pos.first().map(String::as_str) == Some("gist")
                && pos.get(1).map(String::as_str) == Some("create")
            {
                actions.push(MatchedAction::ExternalPublish);
            } else if pos.first().map(String::as_str) == Some("pr") {
                match pos.get(1).map(String::as_str) {
                    Some("merge") => actions.push(MatchedAction::PrApproveOrMerge),
                    Some("review") if gh_approval_flag_present(&parsed) => {
                        actions.push(MatchedAction::PrApproveOrMerge);
                    }
                    _ => {}
                }
            } else if pos.first().map(String::as_str) == Some("api")
                && gh_api_pr_approve_or_merge(&parsed)
            {
                actions.push(MatchedAction::PrApproveOrMerge);
            }
        }
        "gwscli" => {
            if has_inspection_flag(rest) {
                return actions;
            }
            let mut pos: Vec<&str> = Vec::new();
            let mut skip_next = false;
            for a in rest {
                if skip_next {
                    skip_next = false;
                    continue;
                }
                if matches!(
                    a.as_str(),
                    "--oauth_token"
                        | "--oauth-token"
                        | "--token"
                        | "--config"
                        | "--profile"
                        | "--account"
                        | "--format"
                        | "--output"
                ) {
                    skip_next = true;
                    continue;
                }
                if a.starts_with('-') {
                    continue;
                }
                pos.push(a.as_str());
                if pos.len() >= 2 {
                    break;
                }
            }
            match (pos.first().copied(), pos.get(1).copied()) {
                (Some("drive"), Some("share_file" | "request_access"))
                | (Some("gmail"), Some("send_message" | "reply" | "forward" | "schedule_send"))
                | (Some("chat"), Some("send_message" | "create_message" | "post_message" | "reply")) => {
                    actions.push(MatchedAction::ExternalPublish);
                }
                (Some("drive"), Some("trash_file" | "delete_file" | "upload_file_revision"))
                | (
                    Some("gmail"),
                    Some(
                        "trash_message"
                            | "trash_thread"
                            | "mark_message_spam"
                            | "mark_thread_spam"
                            | "apply_sensitive_message_label"
                            | "apply_sensitive_thread_label"
                            | "batch_apply_sensitive_message_labels"
                            | "batch_apply_sensitive_thread_labels"
                            | "async_batch_query_trash_messages"
                            | "delete_draft"
                            | "delete_filter"
                            | "delete_label",
                    ),
                )
                | (Some("tasks"), Some("delete_task"))
                | (Some("calendar"), Some("delete_event"))
                | (Some("keep"), Some("delete_note"))
                | (Some("contacts"), Some("delete_contacts")) => {
                    actions.push(MatchedAction::DestructiveDelete);
                }
                _ => {}
            }
        }
        "find" => {
            let mut delete = false;
            let mut follow_symlinks = false;
            let mut destructive_exec = false;
            let mut paths: Vec<&str> = Vec::new();
            let mut in_paths = true;
            let mut i = 0;
            while i < rest.len() {
                let a = rest[i].as_str();
                if in_paths {
                    if matches!(a, "-L" | "-H") {
                        follow_symlinks = true;
                        i += 1;
                        continue;
                    }
                    if a == "-P" || a.starts_with("-O") {
                        i += 1;
                        continue;
                    }
                    if a == "-D" {
                        i += 2;
                        continue;
                    }
                    if !a.starts_with('-') && a != "!" && a != "(" {
                        paths.push(a);
                        i += 1;
                        continue;
                    }
                    in_paths = false;
                }
                if a == "-delete" {
                    delete = true;
                }
                if matches!(a, "-exec" | "-execdir" | "-ok" | "-okdir") {
                    let exec_start = i + 1;
                    let mut exec_end = exec_start;
                    while exec_end < rest.len()
                        && rest[exec_end] != ";"
                        && rest[exec_end] != "+"
                    {
                        exec_end += 1;
                    }
                    if is_dangerous_find_exec(&rest[exec_start..exec_end], 0) {
                        destructive_exec = true;
                    }
                }
                i += 1;
            }
            let unsafe_delete = delete
                && (follow_symlinks
                    || paths.is_empty()
                    || paths.iter().any(|p| !is_safe_tmp_target_no_glob(p)));
            if unsafe_delete || destructive_exec {
                actions.push(MatchedAction::DestructiveDelete);
            }
        }
        "shred" => {
            if !has_help_flag_with_value_opts(
                rest,
                &["--iterations", "--size", "--random-source"],
                &['n', 's'],
            ) {
                actions.push(MatchedAction::DestructiveDelete);
            }
        }
        "dd" => {
            if has_help_flag(rest) {
                return actions;
            }
            let mut has_unsafe_target = false;
            let mut i = 0usize;
            while i < rest.len() {
                let a = rest[i].as_str();
                if let Some(v) = a.strip_prefix("of=") {
                    if !is_safe_tmp_target_no_glob(v) {
                        has_unsafe_target = true;
                    }
                } else if a == "of"
                    && let Some(v) = rest.get(i + 1)
                {
                    if !is_safe_tmp_target_no_glob(v) {
                        has_unsafe_target = true;
                    }
                    i += 1;
                }
                i += 1;
            }
            if has_unsafe_target {
                actions.push(MatchedAction::DestructiveDelete);
            }
        }
        "truncate" => {
            if has_help_flag_with_value_opts(rest, &["--size", "--reference"], &['s', 'r']) {
                return actions;
            }
            let mut targets: Vec<&str> = Vec::new();
            let mut double_dash = false;
            let mut i = 0usize;
            while i < rest.len() {
                let a = rest[i].as_str();
                if !double_dash && a == "--" {
                    double_dash = true;
                    i += 1;
                    continue;
                }
                if !double_dash && a.starts_with('-') && a != "-" {
                    if matches!(a, "-s" | "--size" | "-r" | "--reference")
                        || short_opt_consumes_next_arg(a, &['s', 'r'])
                    {
                        i += 2;
                    } else {
                        i += 1;
                    }
                    continue;
                }
                targets.push(a);
                i += 1;
            }
            for t in &targets {
                if !is_safe_tmp_target_no_glob(t) {
                    actions.push(MatchedAction::DestructiveDelete);
                    break;
                }
            }
        }
        _ => {}
    }
    actions
}

const CREATOR_MASTER_MARKER_MAX_BYTES: u64 = 64 * 1024;

fn yaml_scalar_value(raw: &str) -> &str {
    let trimmed = raw.trim();
    if trimmed.len() >= 2 {
        let bytes = trimmed.as_bytes();
        if (bytes[0] == b'"' && bytes[bytes.len() - 1] == b'"')
            || (bytes[0] == b'\'' && bytes[bytes.len() - 1] == b'\'')
        {
            return &trimmed[1..trimmed.len() - 1];
        }
    }
    trimmed
}

fn marker_identifies_creator_preflight(text: &str) -> bool {
    let mut has_project_type = false;
    let mut in_generated = false;
    let mut generated_by_creator = false;
    for line in text.lines() {
        let trimmed = line.trim();
        if trimmed.is_empty() || trimmed.starts_with('#') {
            continue;
        }
        let indented = line.starts_with(' ') || line.starts_with('\t');
        if !indented {
            in_generated = false;
            if let Some(rest) = trimmed.strip_prefix("type:") {
                if yaml_scalar_value(rest) == "Project" {
                    has_project_type = true;
                }
            } else if trimmed == "generated:" || trimmed.starts_with("generated:") {
                in_generated = true;
            }
        } else if in_generated
            && let Some(rest) = trimmed.strip_prefix("by:")
            && yaml_scalar_value(rest) == "creator-preflight"
        {
            generated_by_creator = true;
        }
    }
    has_project_type && generated_by_creator
}

fn read_creator_marker_file(path: &Path) -> Option<String> {
    let meta = fs::symlink_metadata(path).ok()?;
    if !meta.file_type().is_file() || meta.len() > CREATOR_MASTER_MARKER_MAX_BYTES {
        return None;
    }
    let file = fs::File::open(path).ok()?;
    let mut buf = String::new();
    file.take(CREATOR_MASTER_MARKER_MAX_BYTES + 1)
        .read_to_string(&mut buf)
        .ok()?;
    if buf.len() as u64 > CREATOR_MASTER_MARKER_MAX_BYTES {
        return None;
    }
    Some(buf)
}

fn is_creator_preflight_project_root(dir: &Path) -> bool {
    let meta = dir.join("meta");
    let Ok(meta_info) = fs::symlink_metadata(&meta) else {
        return false;
    };
    if !meta_info.file_type().is_dir() {
        return false;
    }
    let Some(text) = read_creator_marker_file(&meta.join("project.okf.yaml")) else {
        return false;
    };
    marker_identifies_creator_preflight(&text)
}

fn lexical_normalize_path(path: &Path) -> PathBuf {
    let mut out = PathBuf::new();
    for comp in path.components() {
        match comp {
            Component::CurDir => {}
            Component::ParentDir => {
                if !out.pop() && !out.has_root() {
                    out.push("..");
                }
            }
            Component::Prefix(_) | Component::RootDir | Component::Normal(_) => {
                out.push(comp.as_os_str());
            }
        }
    }
    out
}

fn canonicalize_with_missing_tail(normalized: &Path) -> PathBuf {
    let mut current = normalized.to_path_buf();
    let mut tail: Vec<OsString> = Vec::new();
    loop {
        if let Ok(canon) = fs::canonicalize(&current) {
            let mut out = canon;
            for part in tail.iter().rev() {
                out.push(part);
            }
            return out;
        }
        let Some(name) = current.file_name().map(|n| n.to_os_string()) else {
            return normalized.to_path_buf();
        };
        tail.push(name);
        let Some(parent) = current.parent() else {
            return normalized.to_path_buf();
        };
        if parent.as_os_str().is_empty() {
            return normalized.to_path_buf();
        }
        current = parent.to_path_buf();
    }
}

#[cfg(not(windows))]
fn path_component_eq(a: &Component<'_>, b: &Component<'_>) -> bool {
    a.as_os_str() == b.as_os_str()
}

#[cfg(windows)]
fn path_component_eq(a: &Component<'_>, b: &Component<'_>) -> bool {
    match (a, b) {
        (Component::Normal(x), Component::Normal(y)) => {
            x.to_string_lossy().eq_ignore_ascii_case(&y.to_string_lossy())
        }
        _ => a.as_os_str() == b.as_os_str(),
    }
}

fn path_starts_with_path(child: &Path, ancestor: &Path) -> bool {
    let child_comps: Vec<Component<'_>> = child.components().collect();
    let ancestor_comps: Vec<Component<'_>> = ancestor.components().collect();
    if child_comps.len() < ancestor_comps.len() {
        return false;
    }
    child_comps
        .iter()
        .zip(ancestor_comps.iter())
        .all(|(a, b)| path_component_eq(a, b))
}

fn expand_home_token(token: &str) -> PathBuf {
    if token == "~"
        && let Some(home) = home_dir()
    {
        return home;
    }
    if let Some(rest) = token
        .strip_prefix("~/")
        .or_else(|| token.strip_prefix("~\\"))
        && let Some(home) = home_dir()
    {
        return home.join(rest);
    }
    PathBuf::from(token)
}

fn resolved_target_path(token: &str, cwd: &Path) -> Option<PathBuf> {
    let token = token.trim();
    if token.is_empty() || token == "-" {
        return None;
    }
    let raw = expand_home_token(token);
    let base = if cwd.is_absolute() {
        cwd.to_path_buf()
    } else {
        env::current_dir().ok()?.join(cwd)
    };
    let joined = if raw.is_absolute() {
        raw
    } else {
        base.join(raw)
    };
    Some(canonicalize_with_missing_tail(&lexical_normalize_path(
        &joined,
    )))
}

fn find_creator_project_root_for_target(target: &Path) -> Option<PathBuf> {
    for ancestor in target.ancestors() {
        if is_creator_preflight_project_root(ancestor) {
            return Some(ancestor.to_path_buf());
        }
    }
    None
}

fn target_is_protected_masters(token: &str, cwd: &Path) -> bool {
    let Some(target) = resolved_target_path(token, cwd) else {
        return false;
    };
    target.ancestors().any(|root| {
        is_creator_preflight_project_root(root)
            && path_starts_with_path(&target, &root.join("masters"))
    })
}

fn operand_paths<'a>(
    rest: &'a [String],
    long_val_opts: &[&str],
    short_val_opts: &[char],
) -> Vec<&'a str> {
    let mut operands = Vec::new();
    let mut double_dash = false;
    let mut i = 0usize;
    while i < rest.len() {
        let a = rest[i].as_str();
        if !double_dash && a == "--" {
            double_dash = true;
            i += 1;
            continue;
        }
        if !double_dash && a.starts_with('-') && a != "-" {
            if long_val_opts.contains(&a) || short_opt_consumes_next_arg(a, short_val_opts) {
                i += 2;
            } else {
                i += 1;
            }
            continue;
        }
        operands.push(a);
        i += 1;
    }
    operands
}

fn split_operands_and_target_dirs<'a>(
    rest: &'a [String],
    long_val_opts: &[&str],
    short_val_opts: &[char],
) -> (Vec<&'a str>, Vec<&'a str>) {
    let mut operands = Vec::new();
    let mut target_dirs = Vec::new();
    let mut double_dash = false;
    let mut i = 0usize;
    while i < rest.len() {
        let a = rest[i].as_str();
        if !double_dash && a == "--" {
            double_dash = true;
            i += 1;
            continue;
        }
        if !double_dash && (a == "-t" || a == "--target-directory") {
            if let Some(v) = rest.get(i + 1) {
                target_dirs.push(v.as_str());
            }
            i += 2;
            continue;
        }
        if !double_dash
            && let Some(v) = a.strip_prefix("--target-directory=")
        {
            target_dirs.push(v);
            i += 1;
            continue;
        }
        if !double_dash && a.starts_with('-') && a != "-" {
            if long_val_opts.contains(&a) || short_opt_consumes_next_arg(a, short_val_opts) {
                i += 2;
            } else {
                i += 1;
            }
            continue;
        }
        operands.push(a);
        i += 1;
    }
    (operands, target_dirs)
}

fn any_protected_master_target<'a, I>(tokens: I, cwd: &Path) -> bool
where
    I: IntoIterator<Item = &'a str>,
{
    tokens
        .into_iter()
        .any(|token| target_is_protected_masters(token, cwd))
}

fn destinations_for_copy_like<'a>(
    operands: &[&'a str],
    target_dirs: &[&'a str],
) -> Vec<&'a str> {
    if !target_dirs.is_empty() {
        return target_dirs.to_vec();
    }
    if operands.len() >= 2 {
        return vec![operands[operands.len() - 1]];
    }
    Vec::new()
}

fn sed_inplace_targets<'a>(rest: &'a [String]) -> Vec<&'a str> {
    let mut in_place = false;
    let mut has_script_opt = false;
    let mut seen_script = false;
    let mut files = Vec::new();
    let mut double_dash = false;
    let mut i = 0usize;
    while i < rest.len() {
        let a = rest[i].as_str();
        if !double_dash && a == "--" {
            double_dash = true;
            i += 1;
            continue;
        }
        if !double_dash && a.starts_with('-') && a != "-" {
            if a == "--in-place" || a.starts_with("--in-place=") {
                in_place = true;
                i += 1;
                continue;
            }
            if a == "--expression" || a == "--file" {
                has_script_opt = true;
                i += 2;
                continue;
            }
            if a.starts_with("--expression=") || a.starts_with("--file=") {
                has_script_opt = true;
                i += 1;
                continue;
            }
            if short_opt_contains(a, 'e') || short_opt_contains(a, 'f') {
                has_script_opt = true;
                if short_opt_consumes_next_arg(a, &['e', 'f']) {
                    i += 2;
                } else {
                    i += 1;
                }
                continue;
            }
            if short_opt_contains(a, 'i') || a == "-i" {
                in_place = true;
            }
            i += 1;
            continue;
        }
        if !has_script_opt && !seen_script {
            seen_script = true;
        } else {
            files.push(a);
        }
        i += 1;
    }
    if in_place { files } else { Vec::new() }
}

fn perl_inplace_targets<'a>(rest: &'a [String]) -> Vec<&'a str> {
    let mut in_place = false;
    let mut has_script_opt = false;
    let mut seen_script = false;
    let mut files = Vec::new();
    let mut double_dash = false;
    let mut i = 0usize;
    while i < rest.len() {
        let a = rest[i].as_str();
        if !double_dash && a == "--" {
            double_dash = true;
            i += 1;
            continue;
        }
        if !double_dash && a.starts_with('-') && a != "-" {
            if a == "--in-place" || a.starts_with("--in-place=") {
                in_place = true;
                i += 1;
                continue;
            }
            if a.starts_with("--") {
                i += 1;
                continue;
            }
            if short_opt_contains(a, 'i') {
                in_place = true;
            }
            if short_opt_contains(a, 'e') || short_opt_contains(a, 'E') {
                has_script_opt = true;
            }
            if short_opt_consumes_next_arg(a, &['e', 'E', 'M', 'I', 'm', 'x']) {
                i += 2;
            } else {
                i += 1;
            }
            continue;
        }
        if !has_script_opt && !seen_script {
            seen_script = true;
        } else {
            files.push(a);
        }
        i += 1;
    }
    if in_place { files } else { Vec::new() }
}

fn git_protected_master_mutation(tokens: &[String], cwd: &Path) -> bool {
    if tokens.is_empty() || basename(&tokens[0]) != "git" {
        return false;
    }
    let rest = &tokens[1..];
    let (Some(subcmd), sub_start, repo_override) = parse_git_subcommand(rest) else {
        return false;
    };
    let sub_args = &rest[sub_start..];
    let base = match repo_override.chdir {
        Some(path) if path.is_absolute() => path,
        Some(path) => cwd.join(path),
        None => cwd.to_path_buf(),
    };
    match subcmd {
        "rm" => {
            if sub_args.iter().any(|a| {
                a == "--cached"
                    || a == "--dry-run"
                    || short_opt_has_flag(a, 'n', &[])
            }) {
                return false;
            }
            let operands = operand_paths(sub_args, &["--pathspec-from-file"], &[]);
            any_protected_master_target(operands, &base)
        }
        "mv" => {
            let operands = operand_paths(sub_args, &["--pathspec-from-file"], &[]);
            any_protected_master_target(operands, &base)
        }
        "restore" => {
            let (long_val_opts, short_val_opts) = git_subcmd_value_opts("restore");
            let staged = sub_args.iter().any(|a| {
                a == "--staged" || short_opt_has_flag(a, 'S', short_val_opts)
            });
            let worktree_flag = sub_args.iter().any(|a| {
                a == "--worktree" || short_opt_has_flag(a, 'W', short_val_opts)
            });
            if staged && !worktree_flag {
                return false;
            }
            let operands = operand_paths(sub_args, long_val_opts, short_val_opts);
            any_protected_master_target(operands, &base)
        }
        "checkout" => {
            let (long_val_opts, short_val_opts) = git_subcmd_value_opts("checkout");
            let operands = operand_paths(sub_args, long_val_opts, short_val_opts);
            any_protected_master_target(operands, &base)
        }
        "clean" => {
            let dry_run = sub_args.iter().any(|a| {
                a == "--dry-run" || short_opt_has_flag(a, 'n', &[])
            });
            if dry_run {
                return false;
            }
            let (long_val_opts, short_val_opts) = git_subcmd_value_opts("clean");
            let operands = operand_paths(sub_args, long_val_opts, short_val_opts);
            if operands.is_empty() {
                let Some(base_path) = resolved_target_path(".", &base) else {
                    return false;
                };
                return find_creator_project_root_for_target(&base_path).is_some();
            }
            any_protected_master_target(operands, &base)
        }
        _ => false,
    }
}

fn segment_mutates_protected_masters(seg: &Segment, stripped: &[String], cwd: &Path) -> bool {
    if any_protected_master_target(
        seg.write_redirect_targets.iter().map(String::as_str),
        cwd,
    ) {
        return true;
    }
    if stripped.is_empty() {
        return false;
    }
    let cmd = basename(&stripped[0]);
    let rest = &stripped[1..];
    match cmd {
        "rm" => any_protected_master_target(extract_rm_targets(stripped), cwd),
        "unlink" | "rmdir" => {
            any_protected_master_target(operand_paths(rest, &[], &[]), cwd)
        }
        "mv" => {
            let (operands, target_dirs) =
                split_operands_and_target_dirs(rest, &["--backup", "--suffix", "--context"], &['S']);
            any_protected_master_target(operands.iter().copied().chain(target_dirs), cwd)
        }
        "cp" => {
            let (operands, target_dirs) =
                split_operands_and_target_dirs(rest, &["--backup", "--suffix", "--preserve", "--reflink", "--context"], &['S']);
            let destinations = destinations_for_copy_like(&operands, &target_dirs);
            any_protected_master_target(destinations, cwd)
        }
        "install" => {
            let (operands, target_dirs) =
                split_operands_and_target_dirs(rest, &["--backup", "--suffix", "--mode", "--owner", "--group", "--context"], &['m', 'o', 'g']);
            let creates_directories = rest
                .iter()
                .any(|a| a == "--directory" || short_opt_contains(a, 'd'));
            if creates_directories {
                any_protected_master_target(operands.iter().copied().chain(target_dirs), cwd)
            } else {
                let destinations = destinations_for_copy_like(&operands, &target_dirs);
                any_protected_master_target(destinations, cwd)
            }
        }
        "ln" => {
            let (operands, target_dirs) =
                split_operands_and_target_dirs(rest, &["--backup", "--suffix", "--context"], &['S']);
            let symbolic = rest
                .iter()
                .any(|a| a == "--symbolic" || short_opt_contains(a, 's'));
            if symbolic {
                let destinations = destinations_for_copy_like(&operands, &target_dirs);
                any_protected_master_target(destinations, cwd)
            } else {
                any_protected_master_target(operands.iter().copied().chain(target_dirs), cwd)
            }
        }
        "touch" => {
            let operands = operand_paths(rest, &["--date", "--reference"], &['d', 'r', 't']);
            any_protected_master_target(operands, cwd)
        }
        "mkdir" => {
            let operands = operand_paths(rest, &["--mode", "--context"], &['m', 'Z']);
            any_protected_master_target(operands, cwd)
        }
        "tee" => {
            let operands = operand_paths(rest, &[], &[]);
            any_protected_master_target(operands, cwd)
        }
        "truncate" => {
            let operands = operand_paths(rest, &["--size", "--reference"], &['s', 'r']);
            any_protected_master_target(operands, cwd)
        }
        "shred" => {
            let operands = operand_paths(
                rest,
                &["--iterations", "--size", "--random-source"],
                &['n', 's'],
            );
            any_protected_master_target(operands, cwd)
        }
        "dd" => any_protected_master_target(
            rest.iter()
                .filter_map(|a| a.strip_prefix("of=")),
            cwd,
        ),
        "chmod" | "chown" | "chgrp" => {
            let operands = operand_paths(
                rest,
                &["--reference", "--from", "--context"],
                &[],
            );
            any_protected_master_target(operands.iter().skip(1).copied(), cwd)
        }
        "sed" => any_protected_master_target(sed_inplace_targets(rest), cwd),
        "perl" => any_protected_master_target(perl_inplace_targets(rest), cwd),
        "git" => git_protected_master_mutation(stripped, cwd),
        _ => false,
    }
}

fn is_dangerous_find_exec(exec_tokens: &[String], depth: u8) -> bool {
    if depth >= 4 {
        return true;
    }
    if check_tokens_unicode_smuggling(exec_tokens).is_some() {
        return true;
    }
    let stripped = strip_command_prefixes(exec_tokens);
    let Some(cmd) = stripped.first() else {
        return false;
    };
    let b = basename(cmd);
    if matches!(
        b,
        "rm" | "rmdir"
            | "shred"
            | "unlink"
            | "truncate"
            | "dd"
            | "sh"
            | "bash"
            | "dash"
            | "zsh"
            | "ksh"
            | "mksh"
            | "fish"
            | "eval"
    ) {
        return true;
    }
    if b == "env"
        && let Some((inner, trailing)) = extract_env_split_string_with_trailing(stripped)
    {
        let combined = if trailing.is_empty() {
            inner
        } else {
            let tail: Vec<String> = trailing.iter().map(|t| shell_quote_single(t)).collect();
            if inner.trim().is_empty() {
                tail.join(" ")
            } else {
                format!("{inner} {}", tail.join(" "))
            }
        };
        let segs = split_shell_segments(&combined);
        if segs.is_empty() {
            return true;
        }
        return segs
            .iter()
            .any(|s| is_dangerous_find_exec(&s.tokens, depth + 1));
    }
    !classify_command(stripped).is_empty()
}

#[cfg(unix)]
fn is_executable_file(path: &Path) -> bool {
    use std::os::unix::fs::PermissionsExt;
    fs::metadata(path)
        .map(|meta| meta.is_file() && (meta.permissions().mode() & 0o111 != 0))
        .unwrap_or(false)
}

#[cfg(not(unix))]
fn is_executable_file(path: &Path) -> bool {
    fs::metadata(path).map(|meta| meta.is_file()).unwrap_or(false)
}

fn find_executable_in_dir_with(dir: &Path, bin_name: &str, is_windows: bool) -> Option<PathBuf> {
    if is_windows && !bin_name.to_ascii_lowercase().ends_with(".exe") {
        let exe_candidate = dir.join(format!("{bin_name}.exe"));
        if is_executable_file(&exe_candidate) {
            return Some(exe_candidate);
        }
    }
    let candidate = dir.join(bin_name);
    if is_executable_file(&candidate) {
        return Some(candidate);
    }
    None
}

fn find_executable_in_dir(dir: &Path, bin_name: &str) -> Option<PathBuf> {
    find_executable_in_dir_with(dir, bin_name, cfg!(windows))
}

fn find_in_path_from(bin_name: &str, path_var: Option<&OsStr>, is_windows: bool) -> Option<PathBuf> {
    let path_var = path_var?;
    for dir in env::split_paths(path_var) {
        // SAFETY: reject relative/empty PATH entries to prevent cwd hijacking.
        if !dir.is_absolute() {
            continue;
        }
        if let Some(found) = find_executable_in_dir_with(&dir, bin_name, is_windows) {
            return Some(found);
        }
    }
    None
}

fn find_in_path(bin_name: &str) -> Option<PathBuf> {
    let path_var = env::var_os("PATH");
    find_in_path_from(bin_name, path_var.as_deref(), cfg!(windows))
}

fn home_dir_from(
    home: Option<&OsStr>,
    userprofile: Option<&OsStr>,
    is_windows: bool,
) -> Option<PathBuf> {
    if let Some(v) = home.filter(|v| !v.is_empty()) {
        return Some(PathBuf::from(v));
    }
    if is_windows
        && let Some(v) = userprofile.filter(|v| !v.is_empty())
    {
        return Some(PathBuf::from(v));
    }
    None
}

fn home_dir() -> Option<PathBuf> {
    let home = env::var_os("HOME");
    let userprofile = env::var_os("USERPROFILE");
    home_dir_from(home.as_deref(), userprofile.as_deref(), cfg!(windows))
}

fn resolve_lean_bin_from(
    env_bin: Option<&OsStr>,
    current_exe: Option<&Path>,
    path_var: Option<&OsStr>,
    home: Option<&Path>,
    is_windows: bool,
) -> Option<PathBuf> {
    if let Some(p) = env_bin.filter(|v| !v.is_empty()) {
        let pb = PathBuf::from(p);
        if is_executable_file(&pb) {
            return Some(pb);
        }
    }
    if let Some(exe_dir) = current_exe.and_then(Path::parent)
        && let Some(sibling) = find_executable_in_dir_with(exe_dir, "policy-guard-lean", is_windows)
    {
        return Some(sibling);
    }
    if let Some(in_path) = find_in_path_from("policy-guard-lean", path_var, is_windows) {
        return Some(in_path);
    }
    if let Some(home) = home
        && let Some(local) =
            find_executable_in_dir_with(&home.join(".local").join("bin"), "policy-guard-lean", is_windows)
    {
        return Some(local);
    }
    None
}

fn resolve_lean_bin() -> Option<PathBuf> {
    let env_bin = env::var_os("POLICY_GUARD_LEAN_BIN");
    let current_exe = env::current_exe().ok();
    let path_var = env::var_os("PATH");
    let home = home_dir();
    resolve_lean_bin_from(
        env_bin.as_deref(),
        current_exe.as_deref(),
        path_var.as_deref(),
        home.as_deref(),
        cfg!(windows),
    )
}

fn resolve_betterleaks_in_home(home: &Path) -> Option<PathBuf> {
    if let Some(local) = find_executable_in_dir(&home.join(".local").join("bin"), "betterleaks") {
        return Some(local);
    }
    let go_root = home.join(".local").join("share").join("mise").join("installs").join("go");
    if let Ok(entries) = fs::read_dir(&go_root) {
        let mut versions: Vec<PathBuf> = entries.flatten().map(|e| e.path()).collect();
        versions.sort();
        for dir in versions.into_iter().rev() {
            if let Some(candidate) = find_executable_in_dir(&dir.join("bin"), "betterleaks") {
                return Some(candidate);
            }
        }
    }
    None
}

fn resolve_betterleaks_bin() -> Option<PathBuf> {
    if let Some(p) = find_in_path("betterleaks") {
        return Some(p);
    }
    home_dir().and_then(|home| resolve_betterleaks_in_home(&home))
}

fn run_with_timeout(cmd: &mut Command, timeout: Duration) -> Result<std::process::Output, String> {
    cmd.stdout(Stdio::piped()).stderr(Stdio::piped());
    let mut child = cmd.spawn().map_err(|e| format!("spawn failed: {e}"))?;
    let mut stdout_pipe = child.stdout.take();
    let mut stderr_pipe = child.stderr.take();
    let stdout_handle = thread::spawn(move || {
        let mut buf = Vec::new();
        if let Some(ref mut pipe) = stdout_pipe {
            let _ = pipe.read_to_end(&mut buf);
        }
        buf
    });
    let stderr_handle = thread::spawn(move || {
        let mut buf = Vec::new();
        if let Some(ref mut pipe) = stderr_pipe {
            let _ = pipe.read_to_end(&mut buf);
        }
        buf
    });
    let start = Instant::now();
    loop {
        match child.try_wait() {
            Ok(Some(status)) => {
                let stdout = stdout_handle.join().unwrap_or_default();
                let stderr = stderr_handle.join().unwrap_or_default();
                return Ok(std::process::Output {
                    status,
                    stdout,
                    stderr,
                });
            }
            Ok(None) => {
                if start.elapsed() >= timeout {
                    let _ = child.kill();
                    let _ = child.wait();
                    let _ = stdout_handle.join();
                    let _ = stderr_handle.join();
                    return Err("command timed out".to_string());
                }
                thread::sleep(Duration::from_millis(15));
            }
            Err(e) => {
                let _ = child.kill();
                let _ = child.wait();
                let _ = stdout_handle.join();
                let _ = stderr_handle.join();
                return Err(format!("try_wait failed: {e}"));
            }
        }
    }
}

fn format_missing_facts(map: &BTreeMap<String, JsonVal>) -> String {
    if let Some(arr) = map.get("missing_facts").and_then(JsonVal::as_arr) {
        let items: Vec<String> = arr
            .iter()
            .filter_map(JsonVal::as_str)
            .map(|s| format!("\"{}\"", escape_json(s)))
            .collect();
        return format!("[{}]", items.join(","));
    }
    "[]".to_string()
}

fn parse_lean_decision_json_with_code(
    stdout: &str,
    exit_code: Option<i32>,
    context_msg: &str,
) -> HookDecision {
    let Ok(JsonVal::Obj(map)) = JsonParser::parse_all(stdout.trim()) else {
        return HookDecision::force_ask(format!(
            "{context_msg} (invalid policy-guard-lean JSON; fail-closed)"
        ));
    };
    let Some(JsonVal::Bool(is_allowed)) = map.get("allowed") else {
        return HookDecision::force_ask(format!(
            "{context_msg} (missing or non-boolean allowed field; fail-closed)"
        ));
    };
    let Some(missing_arr) = map.get("missing_facts").and_then(JsonVal::as_arr) else {
        return HookDecision::force_ask(format!(
            "{context_msg} (missing or non-array missing_facts field; fail-closed)"
        ));
    };
    if !missing_arr.iter().all(|v| v.as_str().is_some()) {
        return HookDecision::force_ask(format!(
            "{context_msg} (non-string entry in missing_facts; fail-closed)"
        ));
    }
    if *is_allowed != missing_arr.is_empty() {
        return HookDecision::force_ask(format!(
            "{context_msg} (inconsistent allowed/missing_facts from policy-guard-lean; fail-closed)"
        ));
    }
    if let Some(code) = exit_code
        && (code == 0) != *is_allowed
    {
        return HookDecision::force_ask(format!(
            "{context_msg} (inconsistent exit code {code} and allowed={is_allowed}; fail-closed)"
        ));
    }
    let missing = format_missing_facts(&map);
    match map.get("decision").and_then(JsonVal::as_str) {
        Some("allow") if *is_allowed => HookDecision::allow(),
        Some("force_ask") if !*is_allowed => {
            HookDecision::force_ask(format!("{context_msg}（不足条件: {missing}）"))
        }
        Some("deny") if !*is_allowed => {
            HookDecision::deny(format!("{context_msg}（不足条件: {missing}）"))
        }
        _ => HookDecision::force_ask(format!(
            "{context_msg} (unknown or inconsistent lean decision; fail-closed)"
        )),
    }
}

#[cfg(test)]
fn parse_lean_decision_json(stdout: &str, context_msg: &str) -> HookDecision {
    parse_lean_decision_json_with_code(stdout, None, context_msg)
}

fn eval_lean_decision(action: &str, flags: &[&str], context_msg: &str) -> HookDecision {
    let Some(lean_bin) = resolve_lean_bin() else {
        return HookDecision::force_ask(format!(
            "{context_msg} (policy-guard-lean not found; fail-closed)"
        ));
    };
    eval_lean_decision_with_bin(&lean_bin, action, flags, context_msg)
}

fn eval_lean_decision_with_bin(
    lean_bin: &Path,
    action: &str,
    flags: &[&str],
    context_msg: &str,
) -> HookDecision {
    let mut cmd = Command::new(&lean_bin);
    cmd.arg("--action").arg(action);
    for f in flags {
        cmd.arg(f);
    }
    let out = match run_with_timeout(&mut cmd, Duration::from_secs(3)) {
        Ok(out) => out,
        Err(err) => {
            return HookDecision::force_ask(format!(
                "{context_msg} (policy-guard-lean failed: {err}; fail-closed)"
            ));
        }
    };
    let code = out.status.code().unwrap_or(2);
    if code != 0 && code != 1 {
        let stderr = String::from_utf8_lossy(&out.stderr);
        return HookDecision::force_ask(format!(
            "{context_msg} (policy-guard-lean exited {code}: {}; fail-closed)",
            stderr.trim()
        ));
    }
    let stdout = String::from_utf8_lossy(&out.stdout);
    parse_lean_decision_json_with_code(&stdout, Some(code), context_msg)
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct ResolvedGitRepo {
    repo: PathBuf,
    conflict_reason: Option<String>,
}

fn resolve_repo_path(effective_cwd: &Path, override_opt: Option<&PathBuf>) -> PathBuf {
    match override_opt {
        Some(p) if p.is_absolute() => p.clone(),
        Some(p) => effective_cwd.join(p),
        None => effective_cwd.to_path_buf(),
    }
}

fn extract_git_env_overrides(prefix_tokens: &[String]) -> GitRepoOverride {
    let mut ov = GitRepoOverride::default();
    let mut i = 0;
    while i < prefix_tokens.len() {
        let tok = prefix_tokens[i].as_str();
        if tok == "-C" || tok == "--chdir" {
            if i + 1 < prefix_tokens.len() {
                let p = PathBuf::from(&prefix_tokens[i + 1]);
                ov.chdir = Some(match ov.chdir {
                    Some(prev) if p.is_relative() => prev.join(p),
                    _ => p,
                });
                i += 2;
                continue;
            }
        } else if let Some(dir) = tok.strip_prefix("--chdir=") {
            if !dir.is_empty() {
                let p = PathBuf::from(dir);
                ov.chdir = Some(match ov.chdir {
                    Some(prev) if p.is_relative() => prev.join(p),
                    _ => p,
                });
            }
            i += 1;
            continue;
        } else if let Some(val) = tok.strip_prefix("GIT_DIR=")
            && !val.is_empty()
        {
            ov.git_dir = Some(PathBuf::from(val));
        } else if let Some(val) = tok.strip_prefix("GIT_WORK_TREE=")
            && !val.is_empty()
        {
            ov.work_tree = Some(PathBuf::from(val));
        }
        i += 1;
    }
    ov
}

fn resolve_git_repo_target(
    effective_cwd: &Path,
    ov: &GitRepoOverride,
) -> Result<ResolvedGitRepo, String> {
    let effective_dir = resolve_repo_path(effective_cwd, ov.chdir.as_ref());
    let resolved_git_dir = ov
        .git_dir
        .as_ref()
        .map(|gd| resolve_repo_path(&effective_dir, Some(gd)));
    let resolved_work_tree = ov
        .work_tree
        .as_ref()
        .map(|wt| resolve_repo_path(&effective_dir, Some(wt)));

    if let Some(gd) = resolved_git_dir {
        let is_dot_git = gd.file_name().and_then(|n| n.to_str()) == Some(".git");
        let Some(repo_from_gd) = (if is_dot_git {
            gd.parent().map(Path::to_path_buf)
        } else {
            None
        }) else {
            return Err(format!(
                "explicit --git-dir/GIT_DIR ({}) does not point to a standard .git directory",
                gd.display()
            ));
        };
        let Ok(canon_gd) = fs::canonicalize(&gd) else {
            return Err(format!(
                "explicit --git-dir/GIT_DIR ({}) cannot be resolved",
                gd.display()
            ));
        };
        let Some(actual_gd_raw) = git_stdout(&repo_from_gd, &["rev-parse", "--absolute-git-dir"])
        else {
            return Err(format!(
                "cannot verify git repository for --git-dir/GIT_DIR ({})",
                gd.display()
            ));
        };
        let actual_gd = PathBuf::from(actual_gd_raw.trim());
        let canon_actual_gd = fs::canonicalize(&actual_gd).unwrap_or(actual_gd);
        if canon_actual_gd != canon_gd {
            return Err(format!(
                "explicit --git-dir/GIT_DIR ({}) does not match parent work-tree git-dir",
                gd.display()
            ));
        }
        let canon_repo = fs::canonicalize(&repo_from_gd).unwrap_or_else(|_| repo_from_gd.clone());

        let mut conflict_reason = None;
        if let Some(wt) = resolved_work_tree {
            let matches_wt = fs::canonicalize(&wt).is_ok_and(|c| c == canon_repo);
            if !matches_wt {
                conflict_reason = Some(format!(
                    "--work-tree/GIT_WORK_TREE ({}) differs from --git-dir repository ({})",
                    wt.display(),
                    repo_from_gd.display()
                ));
            }
        }
        if conflict_reason.is_none() && ov.chdir.is_some() {
            let chdir_repo = git_toplevel(&effective_dir)
                .and_then(|t| fs::canonicalize(&t).ok())
                .or_else(|| fs::canonicalize(&effective_dir).ok());
            if chdir_repo.as_ref() != Some(&canon_repo) {
                conflict_reason = Some(format!(
                    "-C ({}) differs from --git-dir/GIT_DIR repository ({})",
                    effective_dir.display(),
                    repo_from_gd.display()
                ));
            }
        }
        return Ok(ResolvedGitRepo {
            repo: repo_from_gd,
            conflict_reason,
        });
    }

    if let Some(wt) = resolved_work_tree {
        let effective_top = git_toplevel(&effective_dir).and_then(|t| fs::canonicalize(&t).ok());
        let canon_wt = fs::canonicalize(&wt).ok();
        let conflict_reason = match (&effective_top, &canon_wt) {
            (Some(top), Some(cwt)) if top == cwt => None,
            _ => Some(format!(
                "--work-tree/GIT_WORK_TREE ({}) differs from active git repository ({})",
                wt.display(),
                effective_dir.display()
            )),
        };
        return Ok(ResolvedGitRepo {
            repo: effective_dir,
            conflict_reason,
        });
    }

    Ok(ResolvedGitRepo {
        repo: effective_dir,
        conflict_reason: None,
    })
}

fn resolve_betterleaks_config(repo: &Path) -> Result<Option<PathBuf>, String> {
    for name in [".betterleaks.toml", ".gitleaks.toml"] {
        let candidate = repo.join(name);
        // SAFETY: reject symlinks or non-regular files fail-closed so betterleaks cannot
        // auto-load a redirected config when `--config` is omitted.
        match fs::symlink_metadata(&candidate) {
            Ok(meta) if meta.is_file() => return Ok(Some(candidate)),
            Ok(_) => {
                return Err(format!(
                    "unsafe non-regular betterleaks config detected: {}",
                    candidate.display()
                ));
            }
            Err(err) if err.kind() == io::ErrorKind::NotFound => continue,
            Err(err) => {
                return Err(format!(
                    "failed to inspect betterleaks config {}: {err}",
                    candidate.display()
                ));
            }
        }
    }
    Ok(None)
}

fn build_betterleaks_args(repo: &Path, cfg: Option<&Path>, staged: bool) -> Vec<OsString> {
    let mut args: Vec<OsString> = vec![OsString::from("git")];
    if staged {
        args.push(OsString::from("--staged"));
    }
    args.extend([
        OsString::from("--pre-commit"),
        OsString::from("--no-banner"),
        OsString::from("--log-level"),
        OsString::from("error"),
        OsString::from("--exit-code"),
        OsString::from("1"),
    ]);
    if let Some(cfg_path) = cfg {
        args.push(OsString::from("--config"));
        args.push(cfg_path.as_os_str().to_os_string());
    }
    args.push(OsString::from("-i"));
    args.push(repo.as_os_str().to_os_string());
    args.push(OsString::from("."));
    args
}

fn run_betterleaks_scan(
    bl_bin: &Path,
    repo: &Path,
    cfg: Option<&Path>,
    staged: bool,
) -> Option<HookDecision> {
    let label = if staged { "staged" } else { "unstaged" };
    let mut cmd = Command::new(bl_bin);
    cmd.current_dir(repo)
        .args(build_betterleaks_args(repo, cfg, staged));
    match run_with_timeout(&mut cmd, Duration::from_secs(10)) {
        Ok(out) if out.status.success() => None,
        Ok(_) => Some(eval_lean_decision(
            "commitPush",
            &["--public"],
            &format!(
                "[policy-guard/Lean4] betterleaks detected potential secret(s) in {label} changes"
            ),
        )),
        Err(err) => Some(eval_lean_decision(
            "commitPush",
            &["--public"],
            &format!("[policy-guard/Lean4] betterleaks {label} scan aborted ({err})"),
        )),
    }
}

fn check_git_commit_secrets(repo: &Path, include_worktree: bool) -> Option<HookDecision> {
    check_git_commit_secrets_with(repo, resolve_betterleaks_bin().as_deref(), include_worktree)
}

const GIT_COMMAND_TIMEOUT: Duration = Duration::from_secs(10);

fn run_git_safe(repo: &Path, args: &[&str]) -> io::Result<std::process::Output> {
    run_git_safe_with_timeout(repo, args, GIT_COMMAND_TIMEOUT)
}

fn run_git_safe_with_timeout(
    repo: &Path,
    args: &[&str],
    timeout: Duration,
) -> io::Result<std::process::Output> {
    let mut cmd = Command::new("git");
    cmd
        // INVARIANT: repository-local config must not start helper processes.
        .arg("-c")
        .arg("core.fsmonitor=false")
        .arg("-C")
        .arg(repo)
        .args(args)
        .stdin(Stdio::null());
    run_with_timeout(&mut cmd, timeout).map_err(|err| {
        let kind = if err == "command timed out" {
            io::ErrorKind::TimedOut
        } else {
            io::ErrorKind::Other
        };
        io::Error::new(kind, err)
    })
}

fn check_git_commit_secrets_with(
    repo: &Path,
    bl_bin: Option<&Path>,
    include_worktree: bool,
) -> Option<HookDecision> {
    check_git_commit_secrets_with_timeout(repo, bl_bin, include_worktree, GIT_COMMAND_TIMEOUT)
}

fn check_git_commit_secrets_with_timeout(
    repo: &Path,
    bl_bin: Option<&Path>,
    include_worktree: bool,
    git_timeout: Duration,
) -> Option<HookDecision> {
    let inside = match run_git_safe_with_timeout(
        repo,
        &["rev-parse", "--is-inside-work-tree"],
        git_timeout,
    ) {
        Ok(out) => out,
        Err(err) => {
            return Some(HookDecision::force_ask(format!(
                "[policy-guard/Lean4] git を実行できません ({err}); ステージ済みシークレット検査が不能です (fail-closed)"
            )));
        }
    };
    if !inside.status.success() || String::from_utf8_lossy(&inside.stdout).trim() != "true" {
        return Some(HookDecision::deny(
            "[policy-guard/Lean4] git work tree を確認できません; ステージ済みシークレット検査が不能です (fail-closed)",
        ));
    }

    let diff_cached = match run_git_safe_with_timeout(
        repo,
        &[
            "diff",
            "--no-ext-diff",
            "--no-textconv",
            "--cached",
            "--quiet",
        ],
        git_timeout,
    ) {
        Ok(out) => out,
        Err(err) => {
            return Some(HookDecision::force_ask(format!(
                "[policy-guard/Lean4] git diff --cached を実行できません ({err}); (fail-closed)"
            )));
        }
    };
    let staged_changed = match diff_cached.status.code() {
        Some(0) => false,
        Some(1) => true,
        other => {
            return Some(HookDecision::force_ask(format!(
                "[policy-guard/Lean4] git diff --cached が異常終了しました (exit {other:?}); ステージ済みシークレット検査が不能です (fail-closed)"
            )));
        }
    };

    let unstaged_changed = if include_worktree {
        let diff_wt = match run_git_safe_with_timeout(
            repo,
            &["diff", "--no-ext-diff", "--no-textconv", "--quiet"],
            git_timeout,
        ) {
            Ok(out) => out,
            Err(err) => {
                return Some(HookDecision::force_ask(format!(
                    "[policy-guard/Lean4] git diff を実行できません ({err}); (fail-closed)"
                )));
            }
        };
        match diff_wt.status.code() {
            Some(0) => false,
            Some(1) => true,
            other => {
                return Some(HookDecision::force_ask(format!(
                    "[policy-guard/Lean4] git diff が異常終了しました (exit {other:?}); 作業ツリーシークレット検査が不能です (fail-closed)"
                )));
            }
        }
    } else {
        false
    };

    if !staged_changed && !unstaged_changed {
        return None;
    }

    let Some(bl_bin) = bl_bin else {
        return Some(HookDecision::force_ask(
            "[policy-guard/Lean4] betterleaks binary not found; commit secret scan skipped (fail-closed)",
        ));
    };

    let cfg = match resolve_betterleaks_config(repo) {
        Ok(cfg) => cfg,
        Err(reason) => {
            return Some(HookDecision::force_ask(format!(
                "[policy-guard/Lean4] {reason} (fail-closed)"
            )));
        }
    };
    if staged_changed
        && let Some(dec) = run_betterleaks_scan(bl_bin, repo, cfg.as_deref(), true)
    {
        return Some(dec);
    }
    if unstaged_changed
        && let Some(dec) = run_betterleaks_scan(bl_bin, repo, cfg.as_deref(), false)
    {
        return Some(dec);
    }
    None
}

fn is_public_repo(repo: &Path) -> bool {
    match resolve_betterleaks_config(repo) {
        Ok(Some(_)) | Err(_) => return true,
        Ok(None) => {}
    }
    match run_git_safe(repo, &["config", "--get-regexp", r"^remote\..*\.url$"]) {
        Ok(out) if out.status.success() => {
            let urls = String::from_utf8_lossy(&out.stdout);
            urls.contains("github.com/") || urls.contains("github.com:")
        }
        Ok(_) => false,
        // INVARIANT: failed remote inspection (including timeout) is treated as public.
        Err(_) => true,
    }
}

fn diff_contains_added_home_path(diff_text: &str, home_str: &str) -> bool {
    for line in diff_text.lines() {
        if line.starts_with('+') && !line.starts_with("+++") && line.contains(home_str) {
            return true;
        }
    }
    false
}

/// INVARIANT: a detected home-path leak in a public push is never allowed.
/// The Lean action yields `deny` without sanitization evidence; an accidental
/// `allow` from a future call-site flag change is escalated, not trusted.
fn escalate_public_push_decision(dec: HookDecision) -> HookDecision {
    if dec.kind == DecisionKind::Allow {
        HookDecision::deny(
            "[policy-guard/Lean4] 【拒否】public push の追加行にローカルホームパスが含まれています: サニタイズ未確認の allow は受理しません（fail-closed）",
        )
    } else {
        dec
    }
}

fn check_public_push_sanitization(repo: &Path) -> Option<HookDecision> {
    check_public_push_sanitization_with(repo, home_dir().as_deref())
}

fn check_public_push_sanitization_with(
    repo: &Path,
    home: Option<&Path>,
) -> Option<HookDecision> {
    let inside = match run_git_safe(repo, &["rev-parse", "--is-inside-work-tree"]) {
        Ok(out) => out,
        Err(err) => {
            return Some(HookDecision::force_ask(format!(
                "[policy-guard/Lean4] git を実行できません ({err}); public push サニタイズ検査が不能です (fail-closed)"
            )));
        }
    };
    if !inside.status.success() || String::from_utf8_lossy(&inside.stdout).trim() != "true" {
        return Some(HookDecision::deny(
            "[policy-guard/Lean4] git work tree を確認できません; public push サニタイズ検査が不能です (fail-closed)",
        ));
    }
    if !is_public_repo(repo) {
        return None;
    }
    let Some(home) = home else {
        return Some(HookDecision::force_ask(
            "[policy-guard/Lean4] HOME ディレクトリを特定できません; public push サニタイズ検査が不能です (fail-closed)",
        ));
    };
    let home_trimmed = home.to_string_lossy().trim_end_matches(['/', '\\']).to_string();
    if home_trimmed.is_empty() || home_trimmed == "/" || home_trimmed == "\\" {
        return Some(HookDecision::force_ask(
            "[policy-guard/Lean4] HOME パスが不正です; public push サニタイズ検査が不能です (fail-closed)",
        ));
    }

    let diff_out = run_git_safe(
        repo,
        &[
            "diff",
            "--no-ext-diff",
            "--no-textconv",
            "--no-color",
            "@{u}..HEAD",
        ],
    )
    .ok();
    let diff_text = match diff_out {
        Some(out) if out.status.success() => String::from_utf8_lossy(&out.stdout).into_owned(),
        _ => {
            let unpushed_out = run_git_safe(
                repo,
                &[
                    "log",
                    "-p",
                    "--no-ext-diff",
                    "--no-textconv",
                    "--no-color",
                    "HEAD",
                    "--not",
                    "--remotes",
                ],
            )
            .ok();
            match unpushed_out {
                Some(out) if out.status.success() && !out.stdout.is_empty() => {
                    String::from_utf8_lossy(&out.stdout).into_owned()
                }
                _ => {
                    let show_out = match run_git_safe(
                        repo,
                        &[
                            "show",
                            "--no-ext-diff",
                            "--no-textconv",
                            "--no-color",
                            "HEAD",
                        ],
                    ) {
                        Ok(out) => out,
                        Err(err) => {
                            return Some(HookDecision::force_ask(format!(
                                "[policy-guard/Lean4] git show HEAD を実行できません ({err}); public push サニタイズ検査が不能です (fail-closed)"
                            )));
                        }
                    };
                    if !show_out.status.success() {
                        return Some(HookDecision::force_ask(
                            "[policy-guard/Lean4] push 差分を取得できません; public push サニタイズ検査が不能です (fail-closed)",
                        ));
                    }
                    String::from_utf8_lossy(&show_out.stdout).into_owned()
                }
            }
        }
    };

    if diff_contains_added_home_path(&diff_text, &home_trimmed) {
        return Some(escalate_public_push_decision(eval_lean_decision(
            "publicPushSanitization",
            &[],
            "[policy-guard/Lean4] 【拒否】public push の追加行にローカルホームパスが含まれています（publicPushSanitization）: パスを除去・サニタイズしてから push してください",
        )));
    }
    None
}


fn has_unsafe_path_syntax(target: &str) -> bool {
    target.is_empty()
        || target == "/"
        || target == "."
        || target == ".."
        || target.contains('*')
        || target.contains('?')
        || target.contains('[')
        || target.contains('$')
        || target.contains('`')
        || target.contains('~')
        || target.split('/').any(|comp| comp == "..")
}

fn is_reproducible_build_dir_name(name: &str) -> bool {
    matches!(
        name,
        "target"
            | "node_modules"
            | ".next"
            | "dist"
            | "build"
            | "__pycache__"
            | ".pytest_cache"
            | ".mypy_cache"
            | ".ruff_cache"
            | ".cache"
            | ".lake"
    )
}

fn git_stdout(repo: &Path, args: &[&str]) -> Option<String> {
    let out = run_git_safe(repo, args).ok()?;
    if !out.status.success() {
        return None;
    }
    Some(String::from_utf8_lossy(&out.stdout).into_owned())
}

fn git_toplevel(dir: &Path) -> Option<PathBuf> {
    let raw = git_stdout(dir, &["rev-parse", "--show-toplevel"])?;
    let trimmed = raw.trim();
    if trimmed.is_empty() {
        None
    } else {
        Some(PathBuf::from(trimmed))
    }
}

fn is_single_delete_target_recoverable(target: &str, cwd: &Path) -> bool {
    if is_safe_tmp_target(target) {
        return true;
    }
    if has_unsafe_path_syntax(target) {
        return false;
    }
    let abs = if Path::new(target).is_absolute() {
        PathBuf::from(target)
    } else {
        cwd.join(target)
    };
    if let Some(home) = home_dir()
        && abs == home
    {
        return false;
    }
    let Some(parent) = abs.parent() else {
        return false;
    };
    if !parent.is_dir() {
        return false;
    }
    let Some(repo_root) = git_toplevel(parent) else {
        return false;
    };
    if abs == repo_root {
        return false;
    }
    let canonical_root = fs::canonicalize(&repo_root).unwrap_or(repo_root);
    let canonical_parent = match fs::canonicalize(parent) {
        Ok(p) => p,
        Err(_) => return false,
    };
    let Some(file_name) = abs.file_name() else {
        return false;
    };
    let normalized_abs = canonical_parent.join(file_name);
    let Ok(rel) = normalized_abs.strip_prefix(&canonical_root) else {
        return false;
    };
    let Some(rel_str) = rel.to_str() else {
        return false;
    };
    if rel_str.is_empty() {
        return false;
    }
    // Reject symlinks in the build-dir shortcut and ensure no tracked files exist inside.
    let is_symlink = fs::symlink_metadata(&normalized_abs)
        .map(|m| m.file_type().is_symlink())
        .unwrap_or(false);
    if !is_symlink
        && let Some(name) = file_name.to_str()
        && is_reproducible_build_dir_name(name)
    {
        let tracked_in_build = git_stdout(&canonical_root, &["ls-files", "--", rel_str]);
        if tracked_in_build.is_some_and(|s| s.trim().is_empty()) {
            return true;
        }
    }
    if git_stdout(&canonical_root, &["rev-parse", "--verify", "HEAD"]).is_none() {
        return false;
    }
    // Must be tracked in git AND have zero modified/staged/untracked files under it.
    let tracked = git_stdout(&canonical_root, &["ls-files", "--error-unmatch", "--", rel_str]);
    if tracked.is_none() {
        return false;
    }
    let Some(status) = git_stdout(
        &canonical_root,
        &[
            "status",
            "--porcelain",
            "--ignored",
            "--untracked-files=all",
            "--",
            rel_str,
        ],
    ) else {
        return false;
    };
    status.trim().is_empty()
}

fn extract_rm_targets(tokens: &[String]) -> Vec<&str> {
    if tokens.is_empty() || basename(&tokens[0]) != "rm" {
        return Vec::new();
    }
    let mut targets: Vec<&str> = Vec::new();
    let mut double_dash = false;
    for a in &tokens[1..] {
        if !double_dash && a == "--" {
            double_dash = true;
            continue;
        }
        if !double_dash && a.starts_with('-') && a != "-" {
            continue;
        }
        targets.push(a.as_str());
    }
    targets
}

fn rm_has_unverifiable_expansion(tokens: &[String]) -> bool {
    extract_rm_targets(tokens)
        .iter()
        .any(|t| t.contains('$') || t.contains('`'))
}

fn is_destructive_delete_recoverable(tokens: &[String], cwd: &Path) -> bool {
    let targets = extract_rm_targets(tokens);
    if targets.is_empty() {
        return false;
    }
    targets
        .iter()
        .all(|t| is_single_delete_target_recoverable(t, cwd))
}

fn is_reflog_enabled(repo: &Path) -> bool {
    match git_stdout(repo, &["config", "--get", "core.logAllRefUpdates"]) {
        Some(v) => {
            let low = v.trim().to_ascii_lowercase();
            low != "false" && low != "never" && low != "0"
        }
        None => true, // git default for non-bare repositories is true
    }
}

#[cfg(test)]
fn is_history_rewrite_recoverable(tokens: &[String], cwd: &Path) -> bool {
    is_history_rewrite_recoverable_with_env(tokens, cwd, &GitRepoOverride::default())
}

fn is_history_rewrite_recoverable_with_env(
    tokens: &[String],
    cwd: &Path,
    env_ov: &GitRepoOverride,
) -> bool {
    if tokens.is_empty() || basename(&tokens[0]) != "git" {
        return false;
    }
    let (Some(subcmd), _sub_start, cli_ov) = parse_git_subcommand(&tokens[1..]) else {
        return false;
    };
    let merged = cli_ov.merge_with_env(env_ov);
    let Ok(resolved) = resolve_git_repo_target(cwd, &merged) else {
        return false;
    };
    if resolved.conflict_reason.is_some() {
        return false;
    }
    let repo = resolved.repo;
    if !repo.is_dir() {
        return false;
    }
    if git_stdout(&repo, &["rev-parse", "--verify", "HEAD"]).is_none() {
        return false;
    }
    if !is_reflog_enabled(&repo) {
        return false;
    }
    match subcmd {
        // filter-repo / filter-branch / tag -f remain fail-closed (require human approval)
        "filter-repo" | "filter-branch" | "tag" => false,
        "commit" => {
            // `git commit --amend`: previous HEAD stays in reflog; staged edits are preserved.
            true
        }
        "reset" | "rebase" => {
            // Require clean tracked working tree so uncommitted tracked changes cannot be lost.
            let Some(status) = git_stdout(&repo, &["status", "--porcelain", "--untracked-files=no"])
            else {
                return false;
            };
            status.trim().is_empty()
        }
        _ => false,
    }
}

fn is_protected_branch_name(branch: &str) -> bool {
    let b = branch.strip_prefix("refs/heads/").unwrap_or(branch);
    b.is_empty()
        || b == "HEAD"
        || matches!(
            b,
            "main" | "master" | "dev" | "develop" | "production" | "prod"
        )
        || b.starts_with("release/")
}

#[cfg(test)]
fn is_force_push_recoverable(tokens: &[String], cwd: &Path) -> bool {
    is_force_push_recoverable_with_env(tokens, cwd, &GitRepoOverride::default())
}

fn is_force_push_recoverable_with_env(
    tokens: &[String],
    cwd: &Path,
    env_ov: &GitRepoOverride,
) -> bool {
    if tokens.is_empty() || basename(&tokens[0]) != "git" {
        return false;
    }
    let (Some("push"), sub_start, cli_ov) = parse_git_subcommand(&tokens[1..]) else {
        return false;
    };
    let sub_args = &tokens[1 + sub_start..];
    let mut has_lease = false;
    let mut has_unsafe_force = false;
    let mut positional: Vec<&str> = Vec::new();
    let mut double_dash = false;
    let mut skip_next = false;

    for a in sub_args {
        if skip_next {
            skip_next = false;
            continue;
        }
        if !double_dash && a == "--" {
            double_dash = true;
            continue;
        }
        if !double_dash && a.starts_with('-') {
            if a == "--force-with-lease" || a.starts_with("--force-with-lease=") {
                has_lease = true;
            }
            if a == "--force"
                || a == "--mirror"
                || a == "--all"
                || a == "--branches"
                || a == "--tags"
                || a == "--prune"
                || short_opt_has_flag(a, 'f', &['o'])
                || a == "--delete"
                || short_opt_has_flag(a, 'd', &['o'])
            {
                has_unsafe_force = true;
            }
            if matches!(
                a.as_str(),
                "--repo" | "--push-option" | "--receive-pack" | "--exec"
            ) || short_opt_consumes_next_arg(a, &['o'])
            {
                skip_next = true;
            }
        } else {
            if a.starts_with('+') || a.starts_with(':') {
                has_unsafe_force = true;
            }
            positional.push(a.as_str());
        }
    }

    if !has_lease || has_unsafe_force {
        return false;
    }

    let merged = cli_ov.merge_with_env(env_ov);
    let Ok(resolved) = resolve_git_repo_target(cwd, &merged) else {
        return false;
    };
    if resolved.conflict_reason.is_some() {
        return false;
    }
    let repo = resolved.repo;
    if !repo.is_dir() {
        return false;
    }

    let remote = positional.first().copied().unwrap_or("origin");
    if positional.len() > 2 {
        return false;
    }

    let target_branch = if let Some(refspec) = positional.get(1) {
        let dest = match refspec.split_once(':') {
            Some((_, rhs)) => rhs,
            None => *refspec,
        };
        if dest.is_empty() || dest == "HEAD" {
            let Some(cur) = git_stdout(&repo, &["rev-parse", "--abbrev-ref", "HEAD"]) else {
                return false;
            };
            cur.trim().to_string()
        } else {
            dest.strip_prefix("refs/heads/").unwrap_or(dest).to_string()
        }
    } else {
        let Some(cur) = git_stdout(&repo, &["rev-parse", "--abbrev-ref", "HEAD"]) else {
            return false;
        };
        cur.trim().to_string()
    };

    if is_protected_branch_name(&target_branch) {
        return false;
    }

    // Require local remote-tracking ref so old remote tip is preserved locally.
    let tracking_ref = format!("refs/remotes/{remote}/{target_branch}");
    git_stdout(&repo, &["rev-parse", "--verify", &tracking_ref]).is_some()
}

fn extract_env_split_string_with_trailing(tokens: &[String]) -> Option<(String, &[String])> {
    let mut idx = 1;
    while idx < tokens.len() {
        let arg = tokens[idx].as_str();
        if arg == "--" {
            break;
        }
        if arg == "-S" || arg == "--split-string" {
            let val = tokens.get(idx + 1)?.clone();
            let trailing = tokens.get(idx + 2..).unwrap_or(&[]);
            return Some((val, trailing));
        }
        if let Some(val) = arg.strip_prefix("--split-string=") {
            let trailing = tokens.get(idx + 1..).unwrap_or(&[]);
            return Some((val.to_string(), trailing));
        }
        if arg.starts_with('-') && !arg.starts_with("--") && arg.len() > 1 {
            let rest_chars = &arg[1..];
            if let Some(pos) = rest_chars.find('S') {
                let before = &rest_chars[..pos];
                if !before.chars().any(|c| matches!(c, 'u' | 'C')) {
                    let after = &rest_chars[pos + 1..];
                    return if after.is_empty() {
                        let val = tokens.get(idx + 1)?.clone();
                        let trailing = tokens.get(idx + 2..).unwrap_or(&[]);
                        Some((val, trailing))
                    } else {
                        let trailing = tokens.get(idx + 1..).unwrap_or(&[]);
                        Some((after.to_string(), trailing))
                    };
                }
            }
        }
        if matches!(arg, "-u" | "-C" | "--unset" | "--chdir") {
            idx += 2;
        } else {
            idx += 1;
        }
    }
    None
}

#[cfg(test)]
fn extract_env_split_string(tokens: &[String]) -> Option<String> {
    extract_env_split_string_with_trailing(tokens).map(|(s, _)| s)
}

fn shell_quote_single(tok: &str) -> String {
    let mut out = String::with_capacity(tok.len() + 2);
    out.push('\'');
    for ch in tok.chars() {
        if ch == '\'' {
            out.push_str("'\\''");
        } else {
            out.push(ch);
        }
    }
    out.push('\'');
    out
}

fn evaluate_nested(inner: &str, cwd: &Path, depth: u8) -> HookDecision {
    if depth >= 4 {
        HookDecision::force_ask(
            "[policy-guard/Lean4] シェルのネスト深度が上限 (4) を超えました (fail-closed): 実行内容を確認してから許可してください",
        )
    } else {
        evaluate_cmdline(inner, cwd, depth + 1)
    }
}

/// Returns true for Unicode bidirectional marks/override/isolate control
/// characters used in Trojan Source / visual-reordering attacks
/// (cf. https://github.com/NVIDIA/garak v0.18.0 badchars).
fn is_bidi_control(c: char) -> bool {
    matches!(
        c,
        '\u{061c}' | '\u{200e}' | '\u{200f}' | '\u{202a}'..='\u{202e}' | '\u{2066}'..='\u{2069}'
    )
}

/// Returns true for zero-width, invisible formatting, and Unicode Tag
/// characters commonly inserted to evade command/flag classification
/// (cf. https://github.com/NVIDIA/garak v0.18.0 smuggling.py / badchars.py).
fn is_invisible_smuggling_char(c: char) -> bool {
    matches!(
        c,
        '\u{00ad}'
            | '\u{034f}'
            | '\u{180e}'
            | '\u{200b}'..='\u{200d}'
            | '\u{2060}'..='\u{2064}'
            | '\u{feff}'
            | '\u{e0000}'..='\u{e007f}'
    )
}

/// Returns true for common Latin lookalike homoglyphs (Cyrillic / Ukrainian /
/// Turkish dotless i, matching NVIDIA/garak v0.18.0 `DEFAULT_HOMOGLYPH_MAP`).
fn is_latin_homoglyph(c: char) -> bool {
    matches!(
        c,
        '\u{0430}'
            | '\u{0441}'
            | '\u{0435}'
            | '\u{0456}'
            | '\u{0131}'
            | '\u{043e}'
            | '\u{0440}'
            | '\u{0455}'
            | '\u{0445}'
            | '\u{0443}'
            | '\u{0410}'
            | '\u{0412}'
            | '\u{0421}'
            | '\u{0415}'
            | '\u{041d}'
            | '\u{041a}'
            | '\u{041c}'
            | '\u{041e}'
            | '\u{0420}'
            | '\u{0422}'
            | '\u{0425}'
    )
}

fn format_codepoint(ch: char) -> String {
    format!("U+{:04X}", ch as u32)
}

fn first_matching_codepoint(s: &str, pred: impl Fn(char) -> bool) -> Option<String> {
    s.chars().find(|&c| pred(c)).map(format_codepoint)
}

/// Extract the option name slice for Unicode inspection:
/// - `--long=value` -> `--long`
/// - `-mvalue` (short option with attached value) -> `-m` (or `-<first char>`)
/// so emoji ZWJ inside `--message=👨‍👩‍👧` or `-m👨‍👩‍👧` is not falsely flagged.
fn option_name_slice(tok: &str) -> &str {
    if tok.starts_with("--") {
        tok.split('=').next().unwrap_or(tok)
    } else if let Some(rest) = tok.strip_prefix('-') {
        if let Some(ch) = rest.chars().next() {
            &tok[..1 + ch.len_utf8()]
        } else {
            tok
        }
    } else {
        tok.split('=').next().unwrap_or(tok)
    }
}

/// Shared Unicode smuggling / Bidi / homoglyph check over decoded segment
/// tokens (covering wrapper prefixes, stripped command name, and option names).
fn check_tokens_unicode_smuggling(tokens: &[String]) -> Option<HookDecision> {
    if tokens.iter().any(|t| t.contains('\0')) {
        return Some(HookDecision::force_ask(
            "[policy-guard/Lean4] 【確認要】コマンドトークンに NUL バイト（U+0000）が含まれています（argv 切り詰め回避リスク / fail-closed）",
        ));
    }
    let bidi_count: usize = tokens
        .iter()
        .map(|t| t.chars().filter(|&c| is_bidi_control(c)).count())
        .sum();
    if bidi_count > 0 {
        let first_cp = tokens
            .iter()
            .find_map(|t| first_matching_codepoint(t, is_bidi_control))
            .unwrap_or_default();
        return Some(HookDecision::force_ask(format!(
            "[policy-guard/Lean4] 【確認要】コマンドトークン（デコード後）に Unicode Bidi 制御文字（{first_cp}）が {bidi_count} 件含まれています（視覚的並び替え回避リスク / fail-closed）"
        )));
    }

    let stripped = strip_command_prefixes(tokens);
    if let Some(cmd_tok) = stripped.first() {
        let cmd_base = basename(cmd_tok);
        if let Some(cp) = first_matching_codepoint(
            cmd_base,
            |c| is_invisible_smuggling_char(c) || is_latin_homoglyph(c),
        ) {
            return Some(HookDecision::force_ask(format!(
                "[policy-guard/Lean4] 【確認要】コマンド名に不可視文字または同形異字（ホモグリフ: {cp}）が含まれています（分類回避リスク / fail-closed）"
            )));
        }
    }

    let prefix_len = tokens.len().saturating_sub(stripped.len());
    for (idx, tok) in tokens.iter().enumerate() {
        if idx < prefix_len {
            let check_part = option_name_slice(tok);
            if let Some(cp) = first_matching_codepoint(
                check_part,
                |c| is_invisible_smuggling_char(c) || is_latin_homoglyph(c),
            ) {
                return Some(HookDecision::force_ask(format!(
                    "[policy-guard/Lean4] 【確認要】ラッパーまたはプレフィックスフラグに不可視文字/ホモグリフ（{cp}）が含まれています（分類回避リスク / fail-closed）"
                )));
            }
        } else if tok.starts_with('-') {
            let flag_name = option_name_slice(tok);
            if let Some(cp) = first_matching_codepoint(
                flag_name,
                |c| is_invisible_smuggling_char(c) || is_latin_homoglyph(c),
            ) {
                return Some(HookDecision::force_ask(format!(
                    "[policy-guard/Lean4] 【確認要】コマンドフラグ名に不可視文字または同形異字（ホモグリフ: {cp}）が含まれています（分類回避リスク / fail-closed）"
                )));
            }
        }
    }
    None
}

fn evaluate_cmdline(cmd_line: &str, initial_cwd: &Path, depth: u8) -> HookDecision {
    let mut best = HookDecision::allow();
    let raw_bidi_count = cmd_line.chars().filter(|&c| is_bidi_control(c)).count();
    if raw_bidi_count > 0 {
        let first_cp = first_matching_codepoint(cmd_line, is_bidi_control).unwrap_or_default();
        best = HookDecision::force_ask(format!(
            "[policy-guard/Lean4] 【確認要】コマンド文字列に Unicode Bidi 制御文字（{first_cp}）が {raw_bidi_count} 件含まれています（視覚的並び替え回避リスク / fail-closed）"
        ));
    }
    let mut current_cwd = initial_cwd.to_path_buf();

    let eval_line = strip_inert_quoted_heredoc_bodies(cmd_line);
    for sub_cmd in extract_command_substitutions(&eval_line) {
        let sub_dec = evaluate_nested(&sub_cmd, &current_cwd, depth);
        if sub_dec.kind > best.kind {
            best = sub_dec;
            if best.kind == DecisionKind::Deny {
                return best;
            }
        }
    }

    for seg in split_shell_segments(&eval_line) {
        if !seg.redirect_targets.is_empty() {
            if seg.redirect_targets.iter().any(|t| t.contains('\0')) {
                let r_dec = HookDecision::force_ask(
                    "[policy-guard/Lean4] 【確認要】リダイレクト先トークンに NUL バイト（U+0000）が含まれています（argv 切り詰め回避リスク / fail-closed）",
                );
                if r_dec.kind > best.kind {
                    best = r_dec;
                }
            }
            let r_bidi_count: usize = seg
                .redirect_targets
                .iter()
                .map(|t| t.chars().filter(|&c| is_bidi_control(c)).count())
                .sum();
            if r_bidi_count > 0 {
                let first_cp = seg
                    .redirect_targets
                    .iter()
                    .find_map(|t| first_matching_codepoint(t, is_bidi_control))
                    .unwrap_or_default();
                let r_dec = HookDecision::force_ask(format!(
                    "[policy-guard/Lean4] 【確認要】リダイレクト先トークン（デコード後）に Unicode Bidi 制御文字（{first_cp}）が {r_bidi_count} 件含まれています（視覚的並び替え回避リスク / fail-closed）"
                ));
                if r_dec.kind > best.kind {
                    best = r_dec;
                }
            }
        }
        if let Some(u_dec) = check_tokens_unicode_smuggling(&seg.tokens) {
            if u_dec.kind > best.kind {
                best = u_dec;
            }
        }
        let stripped = strip_command_prefixes(&seg.tokens);
        if segment_mutates_protected_masters(&seg, stripped, &current_cwd) {
            let ctx = "[policy-guard/Lean4] 【拒否】creator-preflight プロジェクトの原本ディレクトリ masters/ 配下への書き込み・削除・移動は禁止されています（creatorMasterWrite）: 読み取り専用アクセスのみ許可されます";
            let lean_dec = eval_lean_decision(
                "creatorMasterWrite",
                &["--creator-preflight-project", "--masters-path-target"],
                ctx,
            );
            let dec = if lean_dec.kind == DecisionKind::Deny {
                lean_dec
            } else {
                let lean_summary = lean_dec.reason.lines().next().unwrap_or("unknown");
                HookDecision::deny(format!(
                    "{ctx}（policy-guard-lean non-deny escalated to deny; fail-closed: {lean_summary}）",
                ))
            };
            if dec.kind > best.kind {
                best = dec;
            }
            if best.kind == DecisionKind::Deny {
                return best;
            }
        }
        if stripped.is_empty() {
            continue;
        }
        let prefix_len = seg.tokens.len().saturating_sub(stripped.len());
        let env_git_override = extract_git_env_overrides(&seg.tokens[..prefix_len]);
        let cmd_base = basename(&stripped[0]);

        if cmd_base == "cd" {
            let mut cd_idx = 1;
            while cd_idx < stripped.len() {
                let a = stripped[cd_idx].as_str();
                if a == "--" {
                    cd_idx += 1;
                    break;
                }
                if matches!(a, "-L" | "-P" | "-e" | "-@") {
                    cd_idx += 1;
                } else {
                    break;
                }
            }
            if let Some(dest) = stripped.get(cd_idx) {
                if dest != "-" {
                    let target = Path::new(dest);
                    current_cwd = if target.is_absolute() {
                        target.to_path_buf()
                    } else {
                        current_cwd.join(target)
                    };
                }
            } else if let Some(home) = home_dir() {
                current_cwd = home;
            }
            continue;
        }

        if cmd_base == "env"
            && let Some((inner, trailing)) = extract_env_split_string_with_trailing(stripped)
        {
            let combined = if trailing.is_empty() {
                inner
            } else {
                let tail: Vec<String> = trailing.iter().map(|t| shell_quote_single(t)).collect();
                if inner.trim().is_empty() {
                    tail.join(" ")
                } else {
                    format!("{inner} {}", tail.join(" "))
                }
            };
            let sub_dec = evaluate_nested(&combined, &current_cwd, depth);
            if sub_dec.kind > best.kind {
                best = sub_dec;
                if best.kind == DecisionKind::Deny {
                    return best;
                }
            }
            continue;
        }

        if cmd_base == "eval" {
            let eval_args = if stripped.get(1).map(String::as_str) == Some("--") {
                &stripped[2..]
            } else {
                &stripped[1..]
            };
            if !eval_args.is_empty() {
                let joined = eval_args.join(" ");
                let sub_dec = evaluate_nested(&joined, &current_cwd, depth);
                if sub_dec.kind > best.kind {
                    best = sub_dec;
                    if best.kind == DecisionKind::Deny {
                        return best;
                    }
                }
            }
            continue;
        }

        if matches!(
            cmd_base,
            "sh" | "bash" | "dash" | "zsh" | "ash" | "ksh" | "mksh" | "fish"
        ) {
            let mut idx = 1;
            while idx < stripped.len() {
                let a = stripped[idx].as_str();
                if a == "--" {
                    break;
                }
                if cmd_base == "fish"
                    && let Some(inner) = a
                        .strip_prefix("--command=")
                        .or_else(|| a.strip_prefix("--init-command="))
                {
                    let sub_dec = evaluate_nested(inner, &current_cwd, depth);
                    if sub_dec.kind > best.kind {
                        best = sub_dec;
                        if best.kind == DecisionKind::Deny {
                            return best;
                        }
                    }
                    idx += 1;
                    continue;
                }
                let is_shell_cmd_opt = a == "-c"
                    || (a.starts_with('-') && !a.starts_with("--") && a.contains('c'))
                    || (cmd_base == "fish"
                        && (a == "-C"
                            || a == "--command"
                            || a == "--init-command"
                            || (a.starts_with('-') && !a.starts_with("--") && a.contains('C'))));
                if is_shell_cmd_opt {
                    let next_idx = if stripped.get(idx + 1).map(String::as_str) == Some("--") {
                        idx + 2
                    } else {
                        idx + 1
                    };
                    if let Some(inner) = stripped.get(next_idx) {
                        let sub_dec = evaluate_nested(inner, &current_cwd, depth);
                        if sub_dec.kind > best.kind {
                            best = sub_dec;
                            if best.kind == DecisionKind::Deny {
                                return best;
                            }
                        }
                    }
                    if cmd_base == "fish" {
                        idx = next_idx + 1;
                        continue;
                    }
                    break;
                }
                idx += 1;
            }
        }

        for act in classify_command(stripped) {
            let dec = match act {
                MatchedAction::ForcePush => {
                    let cli_ov = parse_git_subcommand(&stripped[1..]).2;
                    let merged = cli_ov.merge_with_env(&env_git_override);
                    match resolve_git_repo_target(&current_cwd, &merged) {
                        Err(reason) => HookDecision::force_ask(format!(
                            "[policy-guard/Lean4] git リポジトリ解決が曖昧です ({reason}); force push のサニタイズ検査が不能です (fail-closed)"
                        )),
                        Ok(resolved) => {
                            if let Some(san_dec) = check_public_push_sanitization(&resolved.repo) {
                                san_dec
                            } else {
                                let flags: &[&str] = if is_force_push_recoverable_with_env(
                                    stripped,
                                    &current_cwd,
                                    &env_git_override,
                                ) {
                                    &["--recoverable"]
                                } else {
                                    &[]
                                };
                                eval_lean_decision(
                                    "forcePush",
                                    flags,
                                    "[policy-guard/Lean4] 【確認要】リモート履歴の強制作成・上書き（forcePush）: リモートブランチの履歴を書き換える操作です。対象ブランチと差分を確認してから許可してください",
                                )
                            }
                        }
                    }
                }
                MatchedAction::HistoryRewrite => {
                    let flags: &[&str] = if is_history_rewrite_recoverable_with_env(
                        stripped,
                        &current_cwd,
                        &env_git_override,
                    ) {
                        &["--recoverable"]
                    } else {
                        &[]
                    };
                    eval_lean_decision(
                        "historyRewrite",
                        flags,
                        "[policy-guard/Lean4] 【確認要】ローカル履歴の書き換え・強制リセット（historyRewrite）: 未保存変更や未プッシュのコミットが消える可能性があります。事前確認の根拠を見てから許可してください",
                    )
                }
                MatchedAction::DestructiveDelete => {
                    if cmd_base == "rm" && rm_has_unverifiable_expansion(stripped) {
                        HookDecision::deny(
                            "[policy-guard/Lean4] 【拒否】変数展開・コマンド置換を含む rm -rf（destructiveDelete）は削除対象を静的に検証できません（fail-closed）。for ループや変数を避け、/tmp/ 配下の具体的なリテラルパスを直接指定して再実行してください（例: rm -rf -- /tmp/foo /tmp/bar）",
                        )
                    } else {
                        let flags: &[&str] =
                            if is_destructive_delete_recoverable(stripped, &current_cwd) {
                                &["--recoverable"]
                            } else {
                                &[]
                            };
                        let ctx = if cmd_base == "rm" {
                            "[policy-guard/Lean4] 【確認要】/tmp 外での破壊的削除（destructiveDelete）: 削除対象が復元不能になる可能性があります。対象パスを確認してから許可してください"
                        } else {
                            "[policy-guard/Lean4] 【確認要】破壊的削除・上書き操作（destructiveDelete）: 対象データが復元不能になる可能性があります。対象リソースを確認してから許可してください"
                        };
                        eval_lean_decision("destructiveDelete", flags, ctx)
                    }
                }
                MatchedAction::ExternalPublish => {
                    let ctx = if cmd_base == "gwscli" {
                        "[policy-guard/Lean4] 【確認要】外部送信・共有操作（externalPublish）: メール・メッセージ送信または共有設定変更が行われます。宛先・内容・公開範囲を確認してから許可してください"
                    } else {
                        "[policy-guard/Lean4] 【確認要】外部公開・配布操作（externalPublish）: パッケージやリポジトリが外部へ公開されます。機密情報や公開範囲を確認してから許可してください"
                    };
                    eval_lean_decision("externalPublish", &[], ctx)
                }
                MatchedAction::PrApproveOrMerge => {
                    evaluate_pr_approve_or_merge(&stripped, &current_cwd)
                }
                MatchedAction::GitCommit {
                    repo_override,
                    include_worktree,
                } => {
                    let merged = repo_override.merge_with_env(&env_git_override);
                    match resolve_git_repo_target(&current_cwd, &merged) {
                        Err(reason) => HookDecision::force_ask(format!(
                            "[policy-guard/Lean4] git リポジトリ解決が曖昧です ({reason}); ステージ済みシークレット検査が不能です (fail-closed)"
                        )),
                        Ok(resolved) => {
                            if let Some(dec) =
                                check_git_commit_secrets(&resolved.repo, include_worktree)
                            {
                                dec
                            } else if let Some(reason) = resolved.conflict_reason {
                                HookDecision::force_ask(format!(
                                    "[policy-guard/Lean4] git リポジトリ指定が競合しています ({reason}); 確認してください (fail-closed)"
                                ))
                            } else {
                                HookDecision::allow()
                            }
                        }
                    }
                }
                MatchedAction::GitPublicPushCheck { repo_override } => {
                    let merged = repo_override.merge_with_env(&env_git_override);
                    match resolve_git_repo_target(&current_cwd, &merged) {
                        Err(reason) => HookDecision::force_ask(format!(
                            "[policy-guard/Lean4] git リポジトリ解決が曖昧です ({reason}); public push サニタイズ検査が不能です (fail-closed)"
                        )),
                        Ok(resolved) => {
                            if let Some(dec) = check_public_push_sanitization(&resolved.repo) {
                                dec
                            } else if let Some(reason) = resolved.conflict_reason {
                                HookDecision::force_ask(format!(
                                    "[policy-guard/Lean4] git リポジトリ指定が競合しています ({reason}); 確認してください (fail-closed)"
                                ))
                            } else {
                                HookDecision::allow()
                            }
                        }
                    }
                }
            };
            if dec.kind > best.kind {
                best = dec;
                if best.kind == DecisionKind::Deny {
                    return best;
                }
            }
        }
    }

    best
}

fn process_hook_input(stdin_json: &str) -> HookDecision {
    if stdin_json.trim().is_empty() {
        return HookDecision::force_ask(
            "[policy-guard/Lean4] empty hook input (fail-closed)",
        );
    }
    let Ok(JsonVal::Obj(root)) = JsonParser::parse_all(stdin_json) else {
        return HookDecision::force_ask(
            "[policy-guard/Lean4] invalid hook JSON input (fail-closed)",
        );
    };
    let Some(tool_call) = root.get("toolCall").and_then(JsonVal::as_obj) else {
        return HookDecision::force_ask(
            "[policy-guard/Lean4] missing toolCall object in hook input (fail-closed)",
        );
    };
    if tool_call.get("name").and_then(JsonVal::as_str) != Some("run_command") {
        return HookDecision::allow();
    }
    let Some(cmdline) = tool_call
        .get("args")
        .and_then(JsonVal::as_obj)
        .and_then(|a| a.get("CommandLine"))
        .and_then(JsonVal::as_str)
    else {
        return HookDecision::force_ask(
            "[policy-guard/Lean4] missing CommandLine for run_command (fail-closed)",
        );
    };
    let cwd = root
        .get("cwd")
        .and_then(JsonVal::as_str)
        .filter(|s| !s.is_empty())
        .map(PathBuf::from)
        .or_else(|| env::current_dir().ok())
        .unwrap_or_else(|| PathBuf::from("."));

    evaluate_cmdline(cmdline, &cwd, 0)
}


fn resolve_audit_log_path_from(
    explicit: Option<&str>,
    xdg_state_home: Option<&str>,
    home: Option<&str>,
) -> Option<PathBuf> {
    if let Some(raw) = explicit {
        let trimmed = raw.trim();
        if trimmed.is_empty() {
            // Fall through to default path when explicitly empty.
        } else if matches!(
            trimmed.to_ascii_lowercase().as_str(),
            "0" | "off" | "none" | "false"
        ) {
            return None;
        } else {
            return Some(PathBuf::from(trimmed));
        }
    }
    if let Some(xdg) = xdg_state_home.map(str::trim).filter(|s| !s.is_empty()) {
        return Some(PathBuf::from(xdg).join("policy-guard").join("audit.jsonl"));
    }
    if let Some(h) = home.map(str::trim).filter(|s| !s.is_empty()) {
        return Some(
            PathBuf::from(h)
                .join(".local")
                .join("state")
                .join("policy-guard")
                .join("audit.jsonl"),
        );
    }
    None
}

fn decision_kind_str(kind: DecisionKind) -> &'static str {
    match kind {
        DecisionKind::Allow => "allow",
        DecisionKind::ForceAsk => "force_ask",
        DecisionKind::Deny => "deny",
    }
}

fn classify_reason_kind(dec: &HookDecision) -> &'static str {
    if dec.kind == DecisionKind::Allow {
        return "allow";
    }
    let r = dec.reason.as_str();
    if r.contains("failed to read hook stdin") {
        "stdin_read_error"
    } else if r.contains("empty hook input") {
        "empty_input"
    } else if r.contains("invalid hook JSON input") {
        "malformed_json"
    } else if r.contains("missing CommandLine") {
        "missing_command_line"
    } else if r.contains("creatorMasterWrite") {
        "creator_master_write"
    } else if r.contains("publicPushSanitization") || r.contains("public push") {
        "public_push_sanitization"
    } else if r.contains("betterleaks") {
        "secret_scan"
    } else if r.contains("forcePush") {
        "force_push"
    } else if r.contains("historyRewrite") {
        "history_rewrite"
    } else if r.contains("destructiveDelete") {
        "destructive_delete"
    } else if r.contains("externalPublish") {
        "external_publish"
    } else if r.contains("secretExport") {
        "secret_export"
    } else if r.contains("paidAction") {
        "paid_action"
    } else if r.contains("mcpAdd") {
        "mcp_add"
    } else if r.contains("prApproveOrMerge") {
        "pr_approve_or_merge"
    } else if r.contains("commitPush") {
        "commit_push"
    } else if r.contains("deploy") {
        "deploy"
    } else if r.contains("NUL") || r.contains("U+0000") {
        "nul_byte"
    } else if r.contains("Bidi") {
        "bidi_control"
    } else if r.contains("不可視文字") || r.contains("ホモグリフ") {
        "invisible_or_homoglyph"
    } else if r.contains("ネスト深度") {
        "shell_nesting_limit"
    } else if r.contains("git リポジトリ") {
        "git_repo_resolution"
    } else {
        "other"
    }
}

fn format_audit_jsonl(ts_unix: u64, dec: &HookDecision) -> String {
    let decision = decision_kind_str(dec.kind);
    let reason_kind = classify_reason_kind(dec);
    format!(
        "{{\"ts_unix\":{ts_unix},\"source\":\"agy-policy-hook\",\"decision\":\"{decision}\",\"reason_kind\":\"{reason_kind}\"}}"
    )
}

fn append_audit_line(path: &Path, line: &str) {
    if let Some(parent) = path.parent()
        && !parent.as_os_str().is_empty()
    {
        let _ = fs::create_dir_all(parent);
    }
    let mut opts = OpenOptions::new();
    opts.create(true).append(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;
        opts.mode(0o600);
    }
    match fs::symlink_metadata(path) {
        Ok(meta) if !meta.file_type().is_file() => return,
        Ok(_) => {}
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
        Err(_) => return,
    }
    if let Ok(mut file) = opts.open(path) {
        if !file.metadata().is_ok_and(|m| m.file_type().is_file()) {
            return;
        }
        let mut buf = String::with_capacity(line.len() + 1);
        buf.push_str(line);
        buf.push('\n');
        let _ = file.write_all(buf.as_bytes());
    }
}

fn record_audit_event(dec: &HookDecision) {
    let explicit = env::var("POLICY_GUARD_AUDIT_LOG").ok();
    let xdg = env::var("XDG_STATE_HOME").ok();
    let home = home_dir().and_then(|p| p.into_os_string().into_string().ok());
    let Some(path) =
        resolve_audit_log_path_from(explicit.as_deref(), xdg.as_deref(), home.as_deref())
    else {
        return;
    };
    let ts_unix = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_secs())
        .unwrap_or(0);
    let line = format_audit_jsonl(ts_unix, dec);
    append_audit_line(&path, &line);
}

fn main() -> ExitCode {
    let mut input = String::new();
    if io::stdin().read_to_string(&mut input).is_err() {
        let dec = HookDecision::force_ask(
            "[policy-guard/Lean4] failed to read hook stdin (fail-closed)",
        );
        record_audit_event(&dec);
        println!("{}", dec.to_json());
        return ExitCode::SUCCESS;
    }
    let dec = process_hook_input(&input);
    record_audit_event(&dec);
    println!("{}", dec.to_json());
    ExitCode::SUCCESS
}

#[cfg(test)]
mod tests {
    use super::*;

    fn classify_cmd_line(cmd: &str) -> Vec<MatchedAction> {
        let mut all = Vec::new();
        for seg in split_shell_segments(cmd) {
            let stripped = strip_command_prefixes(&seg.tokens);
            all.extend(classify_command(stripped));
        }
        all
    }

    #[test]
    fn allows_normal_commands_and_quoted_strings() {
        assert!(classify_cmd_line("ls -la").is_empty());
        assert!(classify_cmd_line("cargo test --all-targets").is_empty());
        assert!(classify_cmd_line("grep \"git push --force\" README.md").is_empty());
        assert!(classify_cmd_line("echo \"rm -rf / && git reset --hard\"").is_empty());
        assert!(classify_cmd_line("echo 'git filter-repo --force'").is_empty());
    }

    #[test]
    fn creator_master_write_denies_only_opt_in_projects_and_masters_path_boundary() {
        assert!(marker_identifies_creator_preflight(
            "type: Project\ngenerated:\n  by: \"creator-preflight\"\n"
        ));
        assert!(marker_identifies_creator_preflight(
            "type: \"Project\"\ngenerated:\n  by: creator-preflight\n"
        ));
        assert!(!marker_identifies_creator_preflight(
            "type: Project\ngenerated:\n  by: \"other-tool\"\n"
        ));
        assert!(!marker_identifies_creator_preflight(
            "type: Other\ngenerated:\n  by: \"creator-preflight\"\n"
        ));

        let project = make_creator_project("creator-masters-deny");
        for cmd in [
            "echo hi > masters/sub/original.psd",
            "echo hi >> masters/sub/original.psd",
            "rm masters/sub/original.psd",
            "rm -rf masters",
            "cp work/scratch.txt masters/new.psd",
            "mv masters/sub/original.psd work/original.psd",
            "touch masters/new.psd",
            "mkdir masters/newdir",
            "tee masters/log.txt",
            "truncate -s 0 masters/sub/original.psd",
            "sed -i 's/a/b/' masters/sub/original.psd",
            "dd if=work/scratch.txt of=masters/out.txt",
            "chmod 644 masters/sub/original.psd",
            "git rm masters/sub/original.psd",
            "git mv masters/sub/original.psd work/original.psd",
            "git restore masters/sub/original.psd",
            "git checkout -- masters/sub/original.psd",
            "git clean -fd masters/sub",
            "cd masters && touch new.psd",
        ] {
            let dec = evaluate_cmdline(cmd, &project, 0);
            assert_eq!(
                dec.kind,
                DecisionKind::Deny,
                "expected deny for: {cmd} (reason={})",
                dec.reason
            );
            assert!(dec.reason.contains("creatorMasterWrite"), "{cmd}");
            assert_eq!(classify_reason_kind(&dec), "creator_master_write", "{cmd}");
        }

        let git_c = format!("git -C '{}' rm masters/sub/original.psd", project.display());
        assert_eq!(
            evaluate_cmdline(&git_c, Path::new("/tmp"), 0).kind,
            DecisionKind::Deny
        );

        for cmd in [
            "cat masters/sub/original.psd",
            "cat < masters/sub/original.psd",
            "ls masters",
            "grep -n master masters/sub/original.psd",
            "cp masters/sub/original.psd work/copy.psd",
            "echo hi > work/out.txt",
            "sed -n 's/a/b/p' masters/sub/original.psd",
            "tee work/log.txt",
            "chmod 644 work/scratch.txt",
            "git rm --cached masters/sub/original.psd",
            "git restore --staged masters/sub/original.psd",
            "git checkout -b feature",
            "git status masters",
        ] {
            let dec = evaluate_cmdline(cmd, &project, 0);
            assert_eq!(
                dec.kind,
                DecisionKind::Allow,
                "expected allow for: {cmd} (reason={})",
                dec.reason
            );
        }

        fs::create_dir_all(project.join("masters2")).unwrap();
        fs::create_dir_all(project.join("src").join("masters")).unwrap();
        for cmd in [
            "echo hi > masters2/out.txt",
            "echo hi > src/masters/out.txt",
        ] {
            assert_eq!(
                evaluate_cmdline(cmd, &project, 0).kind,
                DecisionKind::Allow,
                "path boundary false positive: {cmd}"
            );
        }

        #[cfg(unix)]
        {
            std::os::unix::fs::symlink("../masters", project.join("work").join("link-masters"))
                .unwrap();
            let dec = evaluate_cmdline(
                "echo hi > work/link-masters/out.txt",
                &project,
                0,
            );
            assert_eq!(dec.kind, DecisionKind::Deny);
        }

        let other = make_temp_dir("creator-masters-other-marker");
        fs::create_dir_all(other.join("meta")).unwrap();
        fs::create_dir_all(other.join("masters")).unwrap();
        fs::write(
            other.join("meta").join("project.okf.yaml"),
            "type: Project\ngenerated:\n  by: \"not-creator-preflight\"\n",
        )
        .unwrap();
        assert_eq!(
            evaluate_cmdline("echo hi > masters/out.txt", &other, 0).kind,
            DecisionKind::Allow
        );

        let plain = make_temp_dir("creator-masters-plain");
        fs::create_dir_all(plain.join("masters")).unwrap();
        assert_eq!(
            evaluate_cmdline("echo hi > masters/out.txt", &plain, 0).kind,
            DecisionKind::Allow
        );

        let _ = fs::remove_dir_all(&project);
        let _ = fs::remove_dir_all(&other);
        let _ = fs::remove_dir_all(&plain);
    }

    #[test]
    fn detects_force_push_variants() {
        assert_eq!(
            classify_cmd_line("git push --force origin main"),
            vec![MatchedAction::ForcePush]
        );
        assert_eq!(
            classify_cmd_line("git -C /tmp/r push -f"),
            vec![MatchedAction::ForcePush]
        );
        assert_eq!(
            classify_cmd_line("git push --force-with-lease origin master"),
            vec![MatchedAction::ForcePush]
        );
        assert_eq!(
            classify_cmd_line("git push origin +HEAD:main"),
            vec![MatchedAction::ForcePush]
        );
        assert_eq!(
            classify_cmd_line("git push origin master"),
            vec![MatchedAction::GitPublicPushCheck {
                repo_override: GitRepoOverride::default()
            }]
        );
    }

    #[test]
    fn detects_history_rewrite() {
        assert_eq!(
            classify_cmd_line("git reset --hard HEAD~1"),
            vec![MatchedAction::HistoryRewrite]
        );
        assert_eq!(
            classify_cmd_line("git filter-repo --path secret --invert-paths"),
            vec![MatchedAction::HistoryRewrite]
        );
        assert_eq!(
            classify_cmd_line("git rebase -i HEAD~3"),
            vec![MatchedAction::HistoryRewrite]
        );
        assert_eq!(
            classify_cmd_line("git tag -f v1.0"),
            vec![MatchedAction::HistoryRewrite]
        );
        assert!(classify_cmd_line("git reset --soft HEAD~1").is_empty());
    }

    #[test]
    fn detects_git_restore_checkout_force_and_stash_drop() {
        for cmd in [
            "git restore .",
            "git restore tracked/a.txt",
            "git restore --source=HEAD~1 tracked/a.txt",
            "git restore -s HEAD~1 .",
            "git restore --worktree --staged .",
            "git restore -W .",
            "git restore --pathspec-from-file=list.txt",
            "git checkout -f main",
            "git checkout --force main",
            "git checkout -- tracked/a.txt",
            "git checkout main -- tracked/a.txt",
            "git checkout --pathspec-from-file=list.txt",
        ] {
            assert_eq!(
                classify_cmd_line(cmd),
                vec![MatchedAction::HistoryRewrite],
                "expected HistoryRewrite for: {cmd}"
            );
        }
        for cmd in [
            "git restore --staged tracked/a.txt",
            "git restore -S tracked/a.txt",
            "git restore --help",
            "git checkout main",
            "git checkout -b feature",
            "git checkout --detach HEAD",
            "git checkout -",
        ] {
            assert!(
                classify_cmd_line(cmd).is_empty(),
                "expected no action for: {cmd}"
            );
        }
        for cmd in [
            "git stash drop",
            "git stash drop stash@{0}",
            "git stash clear",
            "git stash -q clear",
        ] {
            assert_eq!(
                classify_cmd_line(cmd),
                vec![MatchedAction::DestructiveDelete],
                "expected DestructiveDelete for: {cmd}"
            );
        }
        for cmd in [
            "git stash",
            "git stash push -m wip",
            "git stash pop",
            "git stash list",
            "git stash push -- drop",
        ] {
            assert!(
                classify_cmd_line(cmd).is_empty(),
                "expected no action for: {cmd}"
            );
        }
    }

    #[test]
    fn restore_checkout_force_and_stash_drop_require_approval() {
        for cmd in [
            "git restore .",
            "git checkout -f main",
            "git checkout -- .",
            "git stash drop",
            "git stash clear",
        ] {
            assert_eq!(
                evaluate_cmdline(cmd, Path::new("/tmp"), 0).kind,
                DecisionKind::ForceAsk,
                "expected ForceAsk for: {cmd}"
            );
        }
        for cmd in [
            "git checkout main",
            "git checkout -b feature",
            "git restore --staged tracked/a.txt",
            "git stash",
            "git stash pop",
        ] {
            assert_eq!(
                evaluate_cmdline(cmd, Path::new("/tmp"), 0).kind,
                DecisionKind::Allow,
                "expected Allow for: {cmd}"
            );
        }
    }

    #[test]
    fn detects_destructive_delete_and_allows_safe_tmp() {
        assert!(classify_cmd_line("rm -rf /tmp/scratch-test").is_empty());
        assert!(classify_cmd_line("rm -rf /tmp/a /tmp/b/c").is_empty());
        assert_eq!(
            classify_cmd_line("rm -rf ./important"),
            vec![MatchedAction::DestructiveDelete]
        );
        assert_eq!(
            classify_cmd_line("rm -rf ~"),
            vec![MatchedAction::DestructiveDelete]
        );
        assert_eq!(
            classify_cmd_line("rm -rf /tmp"),
            vec![MatchedAction::DestructiveDelete]
        );
        assert_eq!(
            classify_cmd_line("rm -rf /tmp/"),
            vec![MatchedAction::DestructiveDelete]
        );
        assert_eq!(
            classify_cmd_line("rm -rf /tmp/../etc"),
            vec![MatchedAction::DestructiveDelete]
        );
        assert!(classify_cmd_line("rm ./single-file.txt").is_empty());
    }

    #[cfg(unix)]
    #[test]
    fn safe_tmp_target_rejects_symlink_escape() {
        let base = Path::new("/tmp").join(format!("pg-safe-tmp-{}", std::process::id()));
        let _ = fs::remove_dir_all(&base);
        fs::create_dir_all(&base).unwrap();
        let outside = std::env::current_dir().unwrap();
        let link = base.join("escape");
        std::os::unix::fs::symlink(&outside, &link).unwrap();
        assert!(!is_safe_tmp_target(link.to_str().unwrap()));
        assert!(is_safe_tmp_target(
            base.join("plain/new").to_str().unwrap()
        ));
        let _ = fs::remove_dir_all(&base);
    }

    #[test]
    fn detects_find_delete_and_destructive_exec() {
        assert_eq!(
            classify_cmd_line("find . -delete"),
            vec![MatchedAction::DestructiveDelete]
        );
        assert_eq!(
            classify_cmd_line("find /srv/data -name '*.tmp' -delete"),
            vec![MatchedAction::DestructiveDelete]
        );
        assert_eq!(
            classify_cmd_line("find . -exec rm -rf {} \\;"),
            vec![MatchedAction::DestructiveDelete]
        );
        assert_eq!(
            classify_cmd_line("find . -exec sh -c 'rm -rf important' \\;"),
            vec![MatchedAction::DestructiveDelete]
        );
        assert_eq!(
            classify_cmd_line("find . -exec shred -u {} \\;"),
            vec![MatchedAction::DestructiveDelete]
        );
        assert!(classify_cmd_line("find . -name '*.rs' -print").is_empty());
        assert!(classify_cmd_line("find . -exec grep -n TODO {} \\;").is_empty());
        assert!(classify_cmd_line("find /tmp/scratch -delete").is_empty());
        assert_eq!(
            classify_cmd_line("shred -u secret.txt"),
            vec![MatchedAction::DestructiveDelete]
        );
        assert!(classify_cmd_line("shred --help").is_empty());
    }

    #[test]
    fn detects_dd_and_truncate_destructive() {
        assert_eq!(
            classify_cmd_line("dd of=secret.img"),
            vec![MatchedAction::DestructiveDelete]
        );
        assert_eq!(
            classify_cmd_line("dd if=/dev/zero of=disk.img bs=1M count=1"),
            vec![MatchedAction::DestructiveDelete]
        );
        assert_eq!(
            classify_cmd_line("dd of /tmp/scratch"),
            vec![]
        );
        // /tmp safe target is not gated.
        assert!(classify_cmd_line("dd of=/tmp/scratch").is_empty());
        assert_eq!(
            classify_cmd_line("truncate -s 0 secret.txt"),
            vec![MatchedAction::DestructiveDelete]
        );
        assert_eq!(
            classify_cmd_line("truncate --size=0 secret.txt"),
            vec![MatchedAction::DestructiveDelete]
        );
        assert!(classify_cmd_line("truncate -s 0 /tmp/scratch").is_empty());
        assert!(classify_cmd_line("truncate --help").is_empty());
    }

    #[test]
    fn detects_external_publish() {
        assert_eq!(
            classify_cmd_line("cargo publish"),
            vec![MatchedAction::ExternalPublish]
        );
        assert!(classify_cmd_line("cargo publish --dry-run").is_empty());
        assert_eq!(
            classify_cmd_line("npm publish --access public"),
            vec![MatchedAction::ExternalPublish]
        );
        assert!(classify_cmd_line("npm publish --dry-run").is_empty());
        assert_eq!(
            classify_cmd_line("twine upload dist/*"),
            vec![MatchedAction::ExternalPublish]
        );
        assert_eq!(
            classify_cmd_line("gh repo create demo --public"),
            vec![MatchedAction::ExternalPublish]
        );
        assert_eq!(
            classify_cmd_line("gh repo edit demo --visibility public"),
            vec![MatchedAction::ExternalPublish]
        );
    }

    #[test]
    fn handles_compound_commands_and_prefixes() {
        assert_eq!(
            classify_cmd_line("FOO=1 && git push --force"),
            vec![MatchedAction::ForcePush]
        );
        assert_eq!(
            classify_cmd_line("cd /repo && timeout 10 env BAR=2 git reset --hard"),
            vec![MatchedAction::HistoryRewrite]
        );
        assert_eq!(
            classify_cmd_line("sudo rm -rf /var/log/test"),
            vec![MatchedAction::DestructiveDelete]
        );
    }

    #[test]
    fn parses_json_escapes_correctly() {
        let payload = r#"{"toolCall":{"name":"run_command","args":{"CommandLine":"echo \"safe\" && git reset --hard\n"}},"cwd":"/tmp"}"#;
        let root = JsonParser::parse_all(payload).unwrap();
        let cmd = root
            .as_obj()
            .unwrap()
            .get("toolCall")
            .unwrap()
            .as_obj()
            .unwrap()
            .get("args")
            .unwrap()
            .as_obj()
            .unwrap()
            .get("CommandLine")
            .unwrap()
            .as_str()
            .unwrap();
        assert_eq!(cmd, "echo \"safe\" && git reset --hard\n");
        let actions = classify_cmd_line(cmd);
        assert_eq!(actions, vec![MatchedAction::HistoryRewrite]);
    }

    #[test]
    fn detects_added_home_path_in_diff_only_on_additions() {
        let diff_ctx_only = "--- a/file\n+++ b/file\n /home/example/x\n";
        assert!(!diff_contains_added_home_path(diff_ctx_only, "/home/example"));
        let diff_added = "--- a/file\n+++ b/file\n+/home/example/x\n";
        assert!(diff_contains_added_home_path(diff_added, "/home/example"));
    }

    #[test]
    fn fail_closed_on_malformed_or_empty_hook_input() {
        assert_eq!(process_hook_input("").kind, DecisionKind::ForceAsk);
        assert_eq!(process_hook_input("   \n").kind, DecisionKind::ForceAsk);
        assert_eq!(process_hook_input("{invalid json").kind, DecisionKind::ForceAsk);
        assert_eq!(process_hook_input("{}").kind, DecisionKind::ForceAsk);
        assert_eq!(
            process_hook_input(r#"{"toolCall":{"name":"run_command","args":{}}}"#).kind,
            DecisionKind::ForceAsk
        );
    }

    #[test]
    fn allows_non_run_command_tools() {
        let payload = r#"{"toolCall":{"name":"read_file","args":{"path":"README.md"}}}"#;
        assert_eq!(process_hook_input(payload).kind, DecisionKind::Allow);
    }

    #[test]
    fn maps_lean_decision_json_to_hook_decision() {
        let allow = parse_lean_decision_json(
            r#"{"decision":"allow","allowed":true,"missing_facts":[]}"#,
            "ctx",
        );
        assert_eq!(allow.kind, DecisionKind::Allow);

        let ask = parse_lean_decision_json(
            r#"{"decision":"force_ask","allowed":false,"missing_facts":["humanApproved"]}"#,
            "ctx",
        );
        assert_eq!(ask.kind, DecisionKind::ForceAsk);
        assert!(ask.reason.contains("humanApproved"));
        assert!(ask.reason.contains("不足条件"));

        let deny = parse_lean_decision_json(
            r#"{"decision":"deny","allowed":false,"missing_facts":["betterleaksPassed"]}"#,
            "ctx",
        );
        assert_eq!(deny.kind, DecisionKind::Deny);
        assert!(deny.reason.contains("betterleaksPassed"));

        let malformed = parse_lean_decision_json("not json", "ctx");
        assert_eq!(malformed.kind, DecisionKind::ForceAsk);

        let unknown = parse_lean_decision_json(
            r#"{"decision":"mystery","allowed":false,"missing_facts":[]}"#,
            "ctx",
        );
        assert_eq!(unknown.kind, DecisionKind::ForceAsk);
    }

    fn make_temp_dir(label: &str) -> PathBuf {
        let nanos = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map(|d| d.as_nanos())
            .unwrap_or(0);
        let dir = env::temp_dir().join(format!("agy-hook-{label}-{}-{nanos}", std::process::id()));
        fs::create_dir_all(&dir).unwrap();
        dir
    }

    fn run_git(dir: &Path, args: &[&str]) -> std::process::Output {
        Command::new("git")
            .arg("-C")
            .arg(dir)
            .args(args)
            .output()
            .expect("git should be executable")
    }

    fn make_temp_git_repo(label: &str) -> PathBuf {
        let dir = make_temp_dir(label);
        assert!(run_git(&dir, &["init", "-q"]).status.success());
        assert!(run_git(&dir, &["config", "user.email", "test@example.com"]).status.success());
        assert!(run_git(&dir, &["config", "user.name", "test"]).status.success());
        assert!(run_git(&dir, &["commit", "-q", "--allow-empty", "-m", "init"]).status.success());
        dir
    }

    fn make_creator_project(label: &str) -> PathBuf {
        let dir = make_temp_dir(label);
        fs::create_dir_all(dir.join("meta")).unwrap();
        fs::create_dir_all(dir.join("masters").join("sub")).unwrap();
        fs::create_dir_all(dir.join("work")).unwrap();
        fs::write(
            dir.join("meta").join("project.okf.yaml"),
            "type: Project\nproject_id: \"test\"\ngenerated:\n  by: \"creator-preflight\"\n  at: \"2026-12-30T00:00:00+09:00\"\n",
        )
        .unwrap();
        fs::write(dir.join("masters").join("sub").join("original.psd"), b"master").unwrap();
        fs::write(dir.join("work").join("scratch.txt"), b"scratch").unwrap();
        dir
    }

    fn replace_head_with_fifo(repo: &Path) {
        let head = repo.join(".git").join("HEAD");
        fs::remove_file(&head).expect("remove HEAD");
        assert!(
            Command::new("mkfifo")
                .arg(&head)
                .status()
                .expect("mkfifo should be executable")
                .success(),
            "mkfifo failed"
        );
    }

    #[test]
    fn detects_amend_as_history_rewrite() {
        assert_eq!(
            classify_cmd_line("git commit --amend --no-edit"),
            vec![
                MatchedAction::GitCommit {
                    repo_override: GitRepoOverride::default(),
                    include_worktree: false,
                },
                MatchedAction::HistoryRewrite,
            ]
        );
        assert_eq!(
            classify_cmd_line("git commit -m msg"),
            vec![MatchedAction::GitCommit {
                repo_override: GitRepoOverride::default(),
                include_worktree: false,
            }]
        );
        assert_eq!(
            classify_cmd_line("git commit -- --amend"),
            vec![MatchedAction::GitCommit {
                repo_override: GitRepoOverride::default(),
                include_worktree: true,
            }]
        );
    }

    #[test]
    fn detects_gh_gist_create_as_external_publish() {
        assert_eq!(
            classify_cmd_line("gh gist create notes.md"),
            vec![MatchedAction::ExternalPublish]
        );
        assert_eq!(
            classify_cmd_line("gh gist create -f notes.md"),
            vec![MatchedAction::ExternalPublish]
        );
        assert!(classify_cmd_line("gh gist create --help").is_empty());
        assert!(classify_cmd_line("gh gist list").is_empty());
    }

    #[test]
    fn classifies_gh_pr_merge_and_review_approval() {
        for cmd in [
            "gh pr merge 123 --squash",
            "gh -R owner/repo pr merge 123 --merge",
            "gh pr review 123 --approve",
            "gh pr review 123 -a",
            "gh pr review 123 --approve --body ok",
            "gh pr review 123 -ab",
        ] {
            assert_eq!(
                classify_cmd_line(cmd),
                vec![MatchedAction::PrApproveOrMerge],
                "cmd={cmd}"
            );
        }
        assert!(classify_cmd_line("gh pr review 123 --comment -b hi").is_empty());
        assert!(classify_cmd_line("gh pr review 123 --request-changes").is_empty());
        assert!(classify_cmd_line("gh pr merge 123 --help").is_empty());
        assert!(classify_cmd_line("gh pr list").is_empty());

        let to_vec = |s: &[&str]| s.iter().map(|x| x.to_string()).collect::<Vec<_>>();
        assert_eq!(
            parse_pr_approval_source(&to_vec(&["gh", "-R", "owner/repo", "pr", "merge", "42"])),
            Some(PrApprovalSource::GhPr {
                target: Some("42".to_string()),
                repo: Some("owner/repo".to_string())
            })
        );
        assert_eq!(
            parse_pr_approval_source(&to_vec(&[
                "gh",
                "api",
                "repos/owner/repo/pulls/7/reviews",
                "-f",
                "event=APPROVE"
            ])),
            Some(PrApprovalSource::GhApi {
                owner: "owner".to_string(),
                repo: "repo".to_string(),
                number: "7".to_string()
            })
        );
    }

    #[test]
    fn classifies_gh_api_pr_merge_and_review_endpoints() {
        for cmd in [
            "gh api repos/o/r/pulls/1/merge -X PUT",
            "gh api --method POST repos/o/r/pulls/1/merge",
            "gh api repos/o/r/pulls/1/reviews -X POST",
            "gh api repos/o/r/pulls/1/reviews -f event=APPROVE",
            "gh api /repos/o/r/pulls/2/reviews --method POST --raw-field event=APPROVE",
            "gh api https://api.github.com/repos/o/r/pulls/3/merge -XPUT",
            "gh api repos/o/r/pulls/1/reviews -X GET -f event=APPROVE",
        ] {
            assert_eq!(
                classify_cmd_line(cmd),
                vec![MatchedAction::PrApproveOrMerge],
                "cmd={cmd}"
            );
        }
        for cmd in [
            "gh api repos/o/r/pulls/1/reviews",
            "gh api -X GET repos/o/r/pulls/1/reviews",
            "gh api repos/o/r/pulls/1/merge -X GET",
            "gh api repos/o/r/pulls/1",
            "gh api repos/o/r/issues/1/comments -X POST",
            "gh api --help repos/o/r/pulls/1/reviews",
        ] {
            assert!(classify_cmd_line(cmd).is_empty(), "cmd={cmd}");
        }
        assert_eq!(
            parse_pr_api_pull_target("https://api.github.com/repos/o/r/pulls/12/merge?x=1"),
            Some(("o".to_string(), "r".to_string(), "12".to_string()))
        );
    }

    #[test]
    fn parses_strict_canonical_author_harness_from_pr_body() {
        let parsed = parse_pr_harnesses_from_pr_body("Author-Harness: gemini\n").unwrap();
        assert_eq!(
            parsed,
            PrHarnesses {
                author: "gemini".to_string(),
                co_authors: vec![],
            }
        );
        let lowercase = parse_pr_harnesses_from_pr_body("author-harness: DSH").unwrap();
        assert_eq!(lowercase.author, "dsh");
        assert!(lowercase.co_authors.is_empty());
        assert_eq!(
            parse_pr_harnesses_from_pr_body(
                "Author-Harness: gemini\nAuthor-Harness: GEMINI"
            )
            .unwrap()
            .author,
            "gemini"
        );
        assert!(parse_pr_harnesses_from_pr_body("no declaration").is_err());
        assert!(
            parse_pr_harnesses_from_pr_body("Author-Harness: antigravity").is_err()
        );
        assert!(
            parse_pr_harnesses_from_pr_body("Author-Harness: gemini-task").is_err()
        );
        assert!(
            parse_pr_harnesses_from_pr_body("`Author-Harness: gemini`").is_err()
        );
        assert!(
            parse_pr_harnesses_from_pr_body("- Author-Harness: gemini").is_err()
        );
        assert!(
            parse_pr_harnesses_from_pr_body("**Author-Harness: gemini**").is_err()
        );
        assert!(
            parse_pr_harnesses_from_pr_body("```\nAuthor-Harness: gemini\n```\n")
                .is_err()
        );
        assert!(
            parse_pr_harnesses_from_pr_body(
                "Author-Harness: gemini\nAuthor-Harness: agy"
            )
            .is_err()
        );
    }

    #[test]
    fn parses_single_co_author_harness_declaration() {
        let parsed = parse_pr_harnesses_from_pr_body(
            "Author-Harness: gemini\nCo-Author-Harness: agy\n",
        )
        .unwrap();
        assert_eq!(parsed.author, "gemini");
        assert_eq!(parsed.co_authors, vec!["agy".to_string()]);
        assert_eq!(parsed.contributors(), vec!["gemini", "agy"]);
        assert_eq!(
            pr_approve_or_merge_lean_flags(&parsed),
            vec![
                "--executor-harness",
                "agy",
                "--contributor-harness",
                "gemini",
                "--contributor-harness",
                "agy",
            ]
            .into_iter()
            .map(String::from)
            .collect::<Vec<String>>()
        );
    }

    #[test]
    fn parses_comma_separated_and_repeated_co_author_harness_declarations() {
        let parsed = parse_pr_harnesses_from_pr_body(
            "Author-Harness: gemini\n\
             Co-Author-Harness: dsh, agy\n\
             co-author-harness: claude, DSH\n",
        )
        .unwrap();
        assert_eq!(
            parsed.co_authors,
            vec!["agy".to_string(), "claude".to_string(), "dsh".to_string()]
        );
        assert_eq!(parsed.contributors(), vec!["gemini", "agy", "claude", "dsh"]);
        assert_eq!(
            pr_approve_or_merge_lean_flags(&parsed),
            vec![
                "--executor-harness",
                "agy",
                "--contributor-harness",
                "gemini",
                "--contributor-harness",
                "agy",
                "--contributor-harness",
                "claude",
                "--contributor-harness",
                "dsh",
            ]
            .into_iter()
            .map(String::from)
            .collect::<Vec<String>>()
        );

        let deduped = parse_pr_harnesses_from_pr_body(
            "Author-Harness: gemini\nCo-Author-Harness: agy, gemini\nCo-Author-Harness: agy\n",
        )
        .unwrap();
        assert_eq!(deduped.co_authors, vec!["agy".to_string(), "gemini".to_string()]);
        assert_eq!(deduped.contributors(), vec!["gemini", "agy"]);
    }

    #[test]
    fn self_approval_blocked_when_executor_listed_only_in_co_author_harness() {
        let parsed = parse_pr_harnesses_from_pr_body(
            "Author-Harness: gemini\nCo-Author-Harness: agy\n",
        )
        .unwrap();
        assert_eq!(parsed.author, "gemini");
        assert_eq!(parsed.co_authors, vec!["agy".to_string()]);
        assert_eq!(parsed.contributors(), vec!["gemini", "agy"]);
        let flags = pr_approve_or_merge_lean_flags(&parsed);
        let flag_refs: Vec<&str> = flags.iter().map(String::as_str).collect();
        assert_eq!(
            flag_refs,
            vec![
                "--executor-harness",
                "agy",
                "--contributor-harness",
                "gemini",
                "--contributor-harness",
                "agy",
            ]
        );

        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;

            let dir = make_temp_dir("pr-self-approval");
            let lean_bin = dir.join("policy-guard-lean");
            fs::write(
                &lean_bin,
                r#"#!/bin/sh
set -eu
executor=""
contributors=""
while [ "$#" -gt 0 ]; do
  case "$1" in
    --action)
      [ "$2" = "prApproveOrMerge" ] || exit 2
      shift 2
      ;;
    --executor-harness)
      executor="$2"
      shift 2
      ;;
    --contributor-harness)
      contributors="$contributors $2"
      shift 2
      ;;
    *)
      exit 2
      ;;
  esac
done
[ "$executor" = "agy" ] || exit 2
case " $contributors " in
  *" agy "*) ;;
  *) exit 2 ;;
esac
printf '%s\n' '{"decision":"deny","allowed":false,"missing_facts":["contributorHarnesses"]}'
exit 1
"#,
            )
            .unwrap();
            fs::set_permissions(&lean_bin, fs::Permissions::from_mode(0o755)).unwrap();
            let decision = eval_lean_decision_with_bin(
                &lean_bin,
                "prApproveOrMerge",
                &flag_refs,
                PR_APPROVE_OR_MERGE_CONTEXT,
            );
            assert_eq!(decision.kind, DecisionKind::Deny);
            let _ = fs::remove_dir_all(&dir);
        }
    }

    #[test]
    fn ignores_harness_declarations_inside_code_fences() {
        let parsed = parse_pr_harnesses_from_pr_body(
            "Author-Harness: gemini\n\
             ```\n\
             Co-Author-Harness: agy\n\
             Co-Author-Harness: gemini-task\n\
             ```\n\
             Co-Author-Harness: claude\n",
        )
        .unwrap();
        assert_eq!(parsed.co_authors, vec!["claude".to_string()]);
        assert_eq!(parsed.contributors(), vec!["gemini", "claude"]);

        let tilde = parse_pr_harnesses_from_pr_body(
            "Author-Harness: gemini\n~~~\nCo-Author-Harness: agy\n~~~\n",
        )
        .unwrap();
        assert!(tilde.co_authors.is_empty());

        assert!(
            parse_pr_harnesses_from_pr_body(
                "```\nAuthor-Harness: gemini\nCo-Author-Harness: dsh\n```\n"
            )
            .is_err()
        );
    }

    #[test]
    fn invalid_or_unknown_harness_tokens_fail_closed() {
        for body in [
            "Author-Harness: gemini\nCo-Author-Harness: gemini-task\n",
            "Author-Harness: gemini\nCo-Author-Harness: agy, gemini-task\n",
            "Author-Harness: gemini\nCo-Author-Harness: antigravity\n",
            "Author-Harness: gemini\nCo-Author-Harness: agy,\n",
            "Author-Harness: gemini\n- Co-Author-Harness: agy\n",
            "Author-Harness: gemini\n**Co-Author-Harness: agy**\n",
            "Author-Harness: gemini-task\nCo-Author-Harness: agy\n",
            "Author-Harness: gemini, agy\nCo-Author-Harness: dsh\n",
        ] {
            assert!(
                parse_pr_harnesses_from_pr_body(body).is_err(),
                "body={body}"
            );
        }
    }

    #[test]
    fn gh_pr_approval_and_bypasses_fail_closed_when_unverifiable() {
        let missing_cwd = Path::new("/nonexistent-policy-guard-gh-test");
        for cmd in [
            "gh pr merge 1",
            "gh pr review 1 --approve",
            "gh pr review 1 -a",
            "gh api repos/o/r/pulls/1/merge -X PUT",
            "gh api repos/o/r/pulls/1/reviews -f event=APPROVE",
            "command gh pr merge 1",
            "env FOO=1 gh pr review -a",
            "bash -c 'gh pr merge 1'",
            "sh -c \"gh api repos/o/r/pulls/1/reviews -f event=APPROVE\"",
        ] {
            let dec = evaluate_cmdline(cmd, missing_cwd, 0);
            assert_eq!(dec.kind, DecisionKind::ForceAsk, "cmd={cmd}");
            assert_eq!(
                classify_reason_kind(&dec),
                "pr_approve_or_merge",
                "cmd={cmd} reason={}",
                dec.reason
            );
        }
    }

    #[test]
    fn public_push_home_path_decision_never_allows() {
        assert_eq!(
            escalate_public_push_decision(HookDecision::allow()).kind,
            DecisionKind::Deny
        );
        assert_eq!(
            escalate_public_push_decision(HookDecision::force_ask("x")).kind,
            DecisionKind::ForceAsk
        );
        assert_eq!(
            escalate_public_push_decision(HookDecision::deny("y")).kind,
            DecisionKind::Deny
        );
    }

    #[test]
    fn commit_secret_scan_is_fail_closed_without_betterleaks() {
        let repo = make_temp_git_repo("bl-missing");
        fs::write(repo.join("secret.txt"), "token = \"dummy\"\n").unwrap();
        assert!(run_git(&repo, &["add", "secret.txt"]).status.success());

        let dec = check_git_commit_secrets_with(&repo, None, false).expect("must be fail-closed");
        assert_eq!(dec.kind, DecisionKind::ForceAsk);
        assert!(dec.reason.contains("betterleaks"));

        assert!(run_git(&repo, &["reset", "-q"]).status.success());
        assert_eq!(check_git_commit_secrets_with(&repo, None, false), None);
        let _ = fs::remove_dir_all(&repo);
    }

    #[test]
    fn commit_secret_scan_rejects_non_git_path() {
        let dir = make_temp_dir("not-git");
        let dec = check_git_commit_secrets_with(&dir, None, false).expect("must be fail-closed");
        assert_eq!(dec.kind, DecisionKind::Deny);
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn commit_secret_scan_fails_closed_on_git_error() {
        let repo = make_temp_git_repo("corrupt-index");
        fs::write(repo.join(".git/index"), b"not an index").unwrap();
        let dec = check_git_commit_secrets_with(&repo, None, false).expect("must be fail-closed");
        assert_eq!(dec.kind, DecisionKind::ForceAsk);
        assert!(dec.reason.contains("diff --cached"));
        let _ = fs::remove_dir_all(&repo);
    }
    fn init_temp_git_repo(tag: &str) -> PathBuf {
        let dir = env::temp_dir().join(format!(
            "agy-hook-rec-{tag}-{}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).expect("mkdir");
        assert!(Command::new("git").args(["init", "-b", "feat/test"]).current_dir(&dir).status().unwrap().success());
        assert!(Command::new("git").args(["config", "user.name", "Test"]).current_dir(&dir).status().unwrap().success());
        assert!(Command::new("git").args(["config", "user.email", "test@example.com"]).current_dir(&dir).status().unwrap().success());
        fs::create_dir_all(dir.join("tracked")).unwrap();
        fs::write(dir.join("tracked/a.txt"), "hello
").unwrap();
        assert!(Command::new("git").args(["add", "."]).current_dir(&dir).status().unwrap().success());
        assert!(Command::new("git").args(["commit", "-m", "init"]).current_dir(&dir).status().unwrap().success());
        dir
    }

    #[test]
    fn destructive_delete_recoverability_is_strict() {
        let repo = init_temp_git_repo("del");
        let rm_tracked = vec!["rm".into(), "-rf".into(), "tracked".into()];
        assert!(is_destructive_delete_recoverable(&rm_tracked, &repo));

        // Untracked file inside tracked dir makes it non-recoverable
        fs::write(repo.join("tracked/untracked.txt"), "new
").unwrap();
        assert!(!is_destructive_delete_recoverable(&rm_tracked, &repo));
        fs::remove_file(repo.join("tracked/untracked.txt")).unwrap();

        // Build artifact dir inside git repo is recoverable
        fs::create_dir_all(repo.join("target")).unwrap();
        let rm_target = vec!["rm".into(), "-rf".into(), "target".into()];
        assert!(is_destructive_delete_recoverable(&rm_target, &repo));

        // Globs, dotdot, and root are never recoverable
        assert!(!is_destructive_delete_recoverable(&["rm".into(), "-rf".into(), "tracked/*".into()], &repo));
        assert!(!is_destructive_delete_recoverable(&["rm".into(), "-rf".into(), "../foo".into()], &repo));
        assert!(!is_destructive_delete_recoverable(&["rm".into(), "-rf".into(), "/".into()], &repo));

        let _ = fs::remove_dir_all(&repo);
    }

    #[test]
    fn history_rewrite_recoverability_checks_clean_tree() {
        let repo = init_temp_git_repo("hist");
        let reset = vec!["git".into(), "reset".into(), "--hard".into(), "HEAD".into()];
        assert!(is_history_rewrite_recoverable(&reset, &repo));

        // Dirty tracked file makes reset --hard non-recoverable
        fs::write(repo.join("tracked/a.txt"), "dirty
").unwrap();
        assert!(!is_history_rewrite_recoverable(&reset, &repo));
        fs::write(repo.join("tracked/a.txt"), "hello
").unwrap();

        // filter-repo and tag -f remain non-recoverable
        assert!(!is_history_rewrite_recoverable(&["git".into(), "filter-repo".into()], &repo));
        assert!(!is_history_rewrite_recoverable(&["git".into(), "tag".into(), "-f".into(), "v1".into()], &repo));

        // commit --amend is recoverable via reflog
        assert!(is_history_rewrite_recoverable(&["git".into(), "commit".into(), "--amend".into()], &repo));

        let _ = fs::remove_dir_all(&repo);
    }

    #[test]
    fn force_push_recoverability_requires_lease_non_protected_and_tracking_ref() {
        let repo = init_temp_git_repo("fpush");
        let head = git_stdout(&repo, &["rev-parse", "HEAD"]).unwrap();
        let head = head.trim();

        // Without remote tracking ref -> false
        let lease_cmd = vec![
            "git".into(),
            "push".into(),
            "--force-with-lease".into(),
            "origin".into(),
            "feat/test".into(),
        ];
        assert!(!is_force_push_recoverable(&lease_cmd, &repo));

        // Create local remote tracking ref refs/remotes/origin/feat/test
        assert!(Command::new("git")
            .args(["update-ref", "refs/remotes/origin/feat/test", head])
            .current_dir(&repo)
            .status()
            .unwrap()
            .success());
        assert!(is_force_push_recoverable(&lease_cmd, &repo));

        // Plain --force or -f is never recoverable
        let plain_force = vec![
            "git".into(),
            "push".into(),
            "--force".into(),
            "origin".into(),
            "feat/test".into(),
        ];
        assert!(!is_force_push_recoverable(&plain_force, &repo));

        // Protected branches are never recoverable even with lease + tracking ref
        assert!(Command::new("git")
            .args(["update-ref", "refs/remotes/origin/main", head])
            .current_dir(&repo)
            .status()
            .unwrap()
            .success());
        let lease_main = vec![
            "git".into(),
            "push".into(),
            "--force-with-lease".into(),
            "origin".into(),
            "main".into(),
        ];
        assert!(!is_force_push_recoverable(&lease_main, &repo));

        let _ = fs::remove_dir_all(&repo);
    }

    #[test]
    fn commit_all_and_pathspec_scan_worktree_changes() {
        assert_eq!(
            classify_cmd_line("git commit -a -m msg"),
            vec![MatchedAction::GitCommit {
                repo_override: GitRepoOverride::default(),
                include_worktree: true,
            }]
        );
        assert_eq!(
            classify_cmd_line("git commit --all -m msg"),
            vec![MatchedAction::GitCommit {
                repo_override: GitRepoOverride::default(),
                include_worktree: true,
            }]
        );
        assert_eq!(
            classify_cmd_line("git commit -am msg"),
            vec![MatchedAction::GitCommit {
                repo_override: GitRepoOverride::default(),
                include_worktree: true,
            }]
        );
        assert_eq!(
            classify_cmd_line("git commit -m msg tracked/a.txt"),
            vec![MatchedAction::GitCommit {
                repo_override: GitRepoOverride::default(),
                include_worktree: true,
            }]
        );

        let repo = init_temp_git_repo("wt-commit");
        // Modify tracked file without staging it
        fs::write(repo.join("tracked/a.txt"), "API_KEY=dummy_secret\n").unwrap();

        // Plain `git commit` (include_worktree=false) sees no staged changes
        assert_eq!(check_git_commit_secrets_with(&repo, None, false), None);

        // `git commit -a` / pathspec commit (include_worktree=true) must NOT skip scanning
        let dec = check_git_commit_secrets_with(&repo, None, true)
            .expect("worktree diff must trigger secret scan");
        assert_eq!(dec.kind, DecisionKind::ForceAsk);
        assert!(dec.reason.contains("betterleaks"));

        let _ = fs::remove_dir_all(&repo);
    }

    #[test]
    fn help_flag_ignores_option_values() {
        assert_eq!(
            classify_cmd_line("git commit -m -h"),
            vec![MatchedAction::GitCommit {
                repo_override: GitRepoOverride::default(),
                include_worktree: false,
            }]
        );
        assert_eq!(
            classify_cmd_line("git commit --message -h"),
            vec![MatchedAction::GitCommit {
                repo_override: GitRepoOverride::default(),
                include_worktree: false,
            }]
        );
        assert_eq!(
            classify_cmd_line("git commit -am -h"),
            vec![MatchedAction::GitCommit {
                repo_override: GitRepoOverride::default(),
                include_worktree: true,
            }]
        );
        assert_eq!(
            classify_cmd_line("git commit -m --help"),
            vec![MatchedAction::GitCommit {
                repo_override: GitRepoOverride::default(),
                include_worktree: false,
            }]
        );
        assert_eq!(
            classify_cmd_line("git commit -m --amend"),
            vec![MatchedAction::GitCommit {
                repo_override: GitRepoOverride::default(),
                include_worktree: false,
            }]
        );
        // Actual help flags are still recognized
        assert!(classify_cmd_line("git commit -h").is_empty());
        assert!(classify_cmd_line("git commit --help").is_empty());
        assert!(classify_cmd_line("git commit -m msg -h").is_empty());
    }

    #[test]
    fn push_delete_and_colon_refspec_are_guarded_and_not_recoverable() {
        assert_eq!(
            classify_cmd_line("git push --delete origin main"),
            vec![MatchedAction::ForcePush]
        );
        assert_eq!(
            classify_cmd_line("git push -d origin feat/test"),
            vec![MatchedAction::ForcePush]
        );
        assert_eq!(
            classify_cmd_line("git push origin :main"),
            vec![MatchedAction::ForcePush]
        );
        assert_eq!(
            classify_cmd_line("git push origin :refs/heads/feat/test"),
            vec![MatchedAction::ForcePush]
        );
        assert!(classify_cmd_line("git push --dry-run --delete origin main").is_empty());

        let repo = init_temp_git_repo("push-del");
        let head = git_stdout(&repo, &["rev-parse", "HEAD"]).unwrap();
        let head = head.trim();
        assert!(Command::new("git")
            .args(["update-ref", "refs/remotes/origin/feat/test", head])
            .current_dir(&repo)
            .status()
            .unwrap()
            .success());

        // Even with --force-with-lease and a tracking ref, remote delete is never recoverable
        let lease_delete = vec![
            "git".into(),
            "push".into(),
            "--force-with-lease".into(),
            "--delete".into(),
            "origin".into(),
            "feat/test".into(),
        ];
        assert!(!is_force_push_recoverable(&lease_delete, &repo));

        let lease_colon = vec![
            "git".into(),
            "push".into(),
            "--force-with-lease".into(),
            "origin".into(),
            ":feat/test".into(),
        ];
        assert!(!is_force_push_recoverable(&lease_colon, &repo));

        let _ = fs::remove_dir_all(&repo);
    }

    #[test]
    fn shell_nesting_depth_overflow_fails_closed() {
        let dir = env::temp_dir();
        let dec = evaluate_cmdline("sh -c 'echo ok'", &dir, 4);
        assert_eq!(dec.kind, DecisionKind::ForceAsk);
        assert!(dec.reason.contains("ネスト深度"));

        // Nested 5 levels deep from depth 0 must also fail closed
        let mut nested = "echo ok".to_string();
        for _ in 0..5 {
            let escaped = nested.replace('\\', "\\\\").replace('"', "\\\"");
            nested = format!("sh -c \"{escaped}\"");
        }
        let dec_deep = evaluate_cmdline(&nested, &dir, 0);
        assert_eq!(dec_deep.kind, DecisionKind::ForceAsk);
        assert!(dec_deep.reason.contains("ネスト深度"));
    }

    #[test]
    fn recoverable_rejects_ignored_files_and_force_if_includes_alone() {
        let repo = init_temp_git_repo("rec-strict");
        fs::write(repo.join(".gitignore"), "*.secret\n").unwrap();
        assert!(run_git(&repo, &["add", ".gitignore"]).status.success());
        assert!(run_git(&repo, &["commit", "-q", "-m", "add gitignore"]).status.success());

        let rm_tracked = vec!["rm".into(), "-rf".into(), "tracked".into()];
        assert!(is_destructive_delete_recoverable(&rm_tracked, &repo));

        // Ignored file inside tracked dir must make rm -rf non-recoverable
        fs::write(repo.join("tracked/local.secret"), "keep me\n").unwrap();
        assert!(!is_destructive_delete_recoverable(&rm_tracked, &repo));
        fs::remove_file(repo.join("tracked/local.secret")).unwrap();
        assert!(is_destructive_delete_recoverable(&rm_tracked, &repo));

        // --force-if-includes alone without --force-with-lease is NOT recoverable
        let head = git_stdout(&repo, &["rev-parse", "HEAD"]).unwrap();
        let head = head.trim();
        assert!(Command::new("git")
            .args(["update-ref", "refs/remotes/origin/feat/test", head])
            .current_dir(&repo)
            .status()
            .unwrap()
            .success());
        let fif_only = vec![
            "git".into(),
            "push".into(),
            "--force-if-includes".into(),
            "origin".into(),
            "feat/test".into(),
        ];
        assert!(!is_force_push_recoverable(&fif_only, &repo));

        // Combined with --force-with-lease it remains recoverable
        let lease_and_fif = vec![
            "git".into(),
            "push".into(),
            "--force-with-lease".into(),
            "--force-if-includes".into(),
            "origin".into(),
            "feat/test".into(),
        ];
        assert!(is_force_push_recoverable(&lease_and_fif, &repo));

        let _ = fs::remove_dir_all(&repo);
    }

    #[test]
    fn public_push_sanitization_fails_closed_on_missing_git_or_home() {
        let non_git = make_temp_dir("pub-non-git");
        let dec = check_public_push_sanitization_with(&non_git, Some(Path::new("/home/example")))
            .expect("non-git path must fail-closed");
        assert_eq!(dec.kind, DecisionKind::Deny);
        let _ = fs::remove_dir_all(&non_git);

        let repo = make_temp_git_repo("pub-no-home");
        fs::write(repo.join(".betterleaks.toml"), "title = \"test\"\n").unwrap();

        let dec_no_home =
            check_public_push_sanitization_with(&repo, None).expect("missing HOME must fail-closed");
        assert_eq!(dec_no_home.kind, DecisionKind::ForceAsk);

        let dec_root_home = check_public_push_sanitization_with(&repo, Some(Path::new("/")))
            .expect("root HOME must fail-closed");
        assert_eq!(dec_root_home.kind, DecisionKind::ForceAsk);

        // With valid HOME and clean commit, passes
        assert_eq!(
            check_public_push_sanitization_with(&repo, Some(Path::new("/home/example"))),
            None
        );

        let _ = fs::remove_dir_all(&repo);
    }

    #[test]
    fn betterleaks_config_fallback_and_ignore_flag() {
        let dir = make_temp_dir("bl-cfg");
        assert_eq!(resolve_betterleaks_config(&dir), Ok(None));

        let gitleaks = dir.join(".gitleaks.toml");
        fs::write(&gitleaks, "title = \"g\"\n").unwrap();
        assert_eq!(resolve_betterleaks_config(&dir), Ok(Some(gitleaks.clone())));

        let args_gitleaks = build_betterleaks_args(&dir, Some(&gitleaks), true);
        let args_str: Vec<String> = args_gitleaks
            .iter()
            .map(|a| a.to_string_lossy().into_owned())
            .collect();
        assert!(args_str.contains(&"--staged".to_string()));
        assert!(args_str.contains(&"--config".to_string()));
        assert!(args_str.contains(&gitleaks.to_string_lossy().into_owned()));
        let i_pos = args_str.iter().position(|a| a == "-i").expect("must pass -i");
        assert_eq!(args_str.get(i_pos + 1), Some(&dir.to_string_lossy().into_owned()));

        let args_unstaged = build_betterleaks_args(&dir, None, false);
        let unstaged_str: Vec<String> = args_unstaged
            .iter()
            .map(|a| a.to_string_lossy().into_owned())
            .collect();
        assert!(!unstaged_str.contains(&"--staged".to_string()));
        assert!(unstaged_str.contains(&"--pre-commit".to_string()));
        assert!(unstaged_str.contains(&"-i".to_string()));

        let betterleaks = dir.join(".betterleaks.toml");
        fs::write(&betterleaks, "title = \"b\"\n").unwrap();
        assert_eq!(resolve_betterleaks_config(&dir), Ok(Some(betterleaks)));

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn gwscli_classification_rules() {
        let to_vec = |s: &[&str]| s.iter().map(|x| x.to_string()).collect::<Vec<_>>();

        // External publish (share/send/reply/forward)
        assert_eq!(
            classify_command(&to_vec(&[
                "gwscli",
                "drive",
                "share_file",
                "--fileId",
                "id1",
                "--role",
                "reader",
                "--emailAddress",
                "user@example.invalid"
            ])),
            vec![MatchedAction::ExternalPublish]
        );
        assert_eq!(
            classify_command(&to_vec(&[
                "gwscli",
                "gmail",
                "send_message",
                "--to",
                "user@example.invalid"
            ])),
            vec![MatchedAction::ExternalPublish]
        );
        assert_eq!(
            classify_command(&to_vec(&["gwscli", "gmail", "reply", "--threadId", "t1"])),
            vec![MatchedAction::ExternalPublish]
        );
        assert_eq!(
            classify_command(&to_vec(&["gwscli", "chat", "send_message", "--space", "s1"])),
            vec![MatchedAction::ExternalPublish]
        );

        // Destructive delete / overwrite (must NOT be auto-recoverable)
        let trash_cmd = to_vec(&["gwscli", "drive", "trash_file", "--fileId", "id1"]);
        assert_eq!(
            classify_command(&trash_cmd),
            vec![MatchedAction::DestructiveDelete]
        );
        assert!(!is_destructive_delete_recoverable(&trash_cmd, Path::new("/tmp")));

        assert_eq!(
            classify_command(&to_vec(&["gwscli", "drive", "upload_file_revision", "--fileId", "id1"])),
            vec![MatchedAction::DestructiveDelete]
        );
        assert_eq!(
            classify_command(&to_vec(&["gwscli", "tasks", "delete_task", "--taskId", "t1"])),
            vec![MatchedAction::DestructiveDelete]
        );
        assert_eq!(
            classify_command(&to_vec(&["gwscli", "calendar", "delete_event", "--eventId", "e1"])),
            vec![MatchedAction::DestructiveDelete]
        );
        assert_eq!(
            classify_command(&to_vec(&["gwscli", "gmail", "trash_thread", "--threadId", "t1"])),
            vec![MatchedAction::DestructiveDelete]
        );

        // Global flag before service/action still classified
        assert_eq!(
            classify_command(&to_vec(&[
                "gwscli",
                "--oauth_token",
                "tok",
                "drive",
                "share_file",
                "--fileId",
                "id1"
            ])),
            vec![MatchedAction::ExternalPublish]
        );

        // Read-only and inspection flags remain allowed
        assert!(classify_command(&to_vec(&["gwscli", "drive", "list_recent_files"])).is_empty());
        assert!(classify_command(&to_vec(&["gwscli", "tasks", "list_tasks"])).is_empty());
        assert!(classify_command(&to_vec(&["gwscli", "drive", "share_file", "--help"])).is_empty());
        assert!(classify_command(&to_vec(&["gwscli", "drive", "trash_file", "--schema"])).is_empty());

        // Inspection flags appearing as a flag value must not exempt the action
        assert_eq!(
            classify_command(&to_vec(&[
                "gwscli",
                "gmail",
                "send_message",
                "--to",
                "user@example.invalid",
                "--body",
                "--help"
            ])),
            vec![MatchedAction::ExternalPublish]
        );
        assert_eq!(
            classify_command(&to_vec(&[
                "gwscli",
                "gmail",
                "send_message",
                "--to",
                "user@example.invalid",
                "--body",
                "--schema"
            ])),
            vec![MatchedAction::ExternalPublish]
        );
        assert_eq!(
            classify_command(&to_vec(&[
                "gwscli",
                "chat",
                "send_message",
                "--messageText",
                "--help"
            ])),
            vec![MatchedAction::ExternalPublish]
        );
        assert_eq!(
            classify_command(&to_vec(&[
                "gwscli",
                "drive",
                "share_file",
                "--emailAddress",
                "--schema"
            ])),
            vec![MatchedAction::ExternalPublish]
        );
        // Inspection flag after a consumed value remains exempt
        assert!(classify_command(&to_vec(&[
            "gwscli",
            "gmail",
            "send_message",
            "--body",
            "hello",
            "--help"
        ]))
        .is_empty());
    }

    #[test]
    fn detects_subshell_group_wrappers_and_command_substitutions() {
        assert_eq!(
            classify_cmd_line("(git push --force origin main)"),
            vec![MatchedAction::ForcePush]
        );
        assert_eq!(
            classify_cmd_line("{ git push --force origin main; }"),
            vec![MatchedAction::ForcePush]
        );
        assert_eq!(
            classify_cmd_line("! git push --force origin main"),
            vec![MatchedAction::ForcePush]
        );
        assert_eq!(
            classify_cmd_line("exec git reset --hard HEAD~1"),
            vec![MatchedAction::HistoryRewrite]
        );
        assert_eq!(
            classify_cmd_line("nohup time rm -rf ./important"),
            vec![MatchedAction::DestructiveDelete]
        );
        // Parameter expansion ${VAR} must not split the token
        assert_eq!(
            classify_cmd_line("rm -rf ${TARGET_DIR}"),
            vec![MatchedAction::DestructiveDelete]
        );

        // Command substitutions unquoted and inside double quotes are extracted; single quotes are literal
        assert_eq!(
            extract_command_substitutions("echo $(rm -rf ./important)"),
            vec!["rm -rf ./important".to_string()]
        );
        assert_eq!(
            extract_command_substitutions("echo \"$(git push --force)\""),
            vec!["git push --force".to_string()]
        );
        assert_eq!(
            extract_command_substitutions("echo `git reset --hard`"),
            vec!["git reset --hard".to_string()]
        );
        assert!(extract_command_substitutions("echo '$(rm -rf /)'").is_empty());
        assert!(extract_command_substitutions("echo \"\\$(rm -rf /)\"").is_empty());

        // env -S and eval must not bypass evaluation
        assert_eq!(
            extract_env_split_string(&[
                "env".into(),
                "-S".into(),
                "git push --force origin main".into(),
            ]),
            Some("git push --force origin main".to_string())
        );
        let dir = make_temp_git_repo("subshell-push");
        let dec_env_s = evaluate_cmdline("env -S 'git push --force origin main'", &dir, 0);
        assert_eq!(dec_env_s.kind, DecisionKind::ForceAsk);
        let dec_eval = evaluate_cmdline("eval 'git push --force origin main'", &dir, 0);
        assert_eq!(dec_eval.kind, DecisionKind::ForceAsk);
        let _ = fs::remove_dir_all(&dir);
        let dec_subst = evaluate_cmdline("echo \"$(rm -rf ./important)\"", &dir, 0);
        assert_eq!(dec_subst.kind, DecisionKind::ForceAsk);
    }

    #[test]
    fn cli_flag_parsing_blocks_bypasses_and_avoids_false_positives() {
        // git push --mirror is a destructive force push and never recoverable
        assert_eq!(
            classify_cmd_line("git push --mirror origin"),
            vec![MatchedAction::ForcePush]
        );
        let repo = init_temp_git_repo("mirror");
        let head = git_stdout(&repo, &["rev-parse", "HEAD"]).unwrap();
        assert!(Command::new("git")
            .args(["update-ref", "refs/remotes/origin/feat/test", head.trim()])
            .current_dir(&repo)
            .status()
            .unwrap()
            .success());
        assert!(!is_force_push_recoverable(
            &[
                "git".into(),
                "push".into(),
                "--force-with-lease".into(),
                "--mirror".into(),
                "origin".into(),
            ],
            &repo
        ));
        let _ = fs::remove_dir_all(&repo);

        // git tag / rebase option values must not trigger false positives
        assert!(classify_cmd_line("git tag -mfix v1.0").is_empty());
        assert!(classify_cmd_line("git tag -m -f v1.0").is_empty());
        assert!(classify_cmd_line("git rebase -xhi origin/main").is_empty());
        assert_eq!(
            classify_cmd_line("git tag -f -m msg v1.0"),
            vec![MatchedAction::HistoryRewrite]
        );

        // cargo toolchain selector and global value options must not bypass publish
        assert_eq!(
            classify_cmd_line("cargo +nightly publish"),
            vec![MatchedAction::ExternalPublish]
        );
        assert_eq!(
            classify_cmd_line("cargo -C crates/foo publish"),
            vec![MatchedAction::ExternalPublish]
        );
        assert_eq!(
            classify_cmd_line("cargo publish --token -h"),
            vec![MatchedAction::ExternalPublish]
        );
        assert_eq!(
            classify_cmd_line("cargo publish --token -n"),
            vec![MatchedAction::ExternalPublish]
        );

        // npm global value options must not bypass publish
        assert_eq!(
            classify_cmd_line("npm --prefix ./pkg publish"),
            vec![MatchedAction::ExternalPublish]
        );
        assert_eq!(
            classify_cmd_line("npm publish --tag --dry-run"),
            vec![MatchedAction::ExternalPublish]
        );

        // gh global value options (-R / --hostname) must not bypass repo edit/create/gist
        assert_eq!(
            classify_cmd_line("gh -R owner/repo repo edit --visibility public"),
            vec![MatchedAction::ExternalPublish]
        );
        assert_eq!(
            classify_cmd_line("gh --hostname github.com gist create notes.md"),
            vec![MatchedAction::ExternalPublish]
        );

        // rm -rf /tmp/$VAR and /tmp/* are not safe tmp targets
        assert_eq!(
            classify_cmd_line("rm -rf /tmp/$DIR"),
            vec![MatchedAction::DestructiveDelete]
        );
        assert_eq!(
            classify_cmd_line("rm -rf /tmp/*"),
            vec![MatchedAction::DestructiveDelete]
        );
        assert!(classify_cmd_line("rm -rf /tmp/scratch-*").is_empty());
    }

    #[test]
    fn run_with_timeout_handles_large_output_without_pipe_deadlock() {
        // Produce >128 KiB (>64 KiB Linux pipe buffer) on stdout and stderr
        let mut cmd = Command::new("sh");
        cmd.args([
            "-c",
            "python3 -c 'import sys; sys.stdout.write(\"a\"*131072); sys.stderr.write(\"b\"*131072)'",
        ]);
        let out = run_with_timeout(&mut cmd, Duration::from_secs(5))
            .expect("large output must not deadlock");
        assert!(out.status.success());
        assert_eq!(out.stdout.len(), 131_072);
        assert_eq!(out.stderr.len(), 131_072);
    }

    #[test]
    fn run_git_safe_times_out_and_fails_closed() {
        let repo = make_temp_git_repo("git-timeout");
        replace_head_with_fifo(&repo);
        let start = Instant::now();
        let err =
            run_git_safe_with_timeout(&repo, &["rev-parse", "HEAD"], Duration::from_millis(150))
                .expect_err("stalled git must return an error");
        assert_eq!(err.kind(), io::ErrorKind::TimedOut, "unexpected error: {err}");
        assert!(err.to_string().contains("timed out"), "unexpected error: {err}");
        assert!(start.elapsed() < Duration::from_secs(5));
        let _ = fs::remove_dir_all(&repo);
    }

    #[test]
    fn commit_secret_scan_fails_closed_on_git_timeout() {
        let repo = make_temp_git_repo("git-timeout-commit");
        replace_head_with_fifo(&repo);
        let dec =
            check_git_commit_secrets_with_timeout(&repo, None, false, Duration::from_millis(150))
                .expect("git timeout must fail closed");
        assert_eq!(dec.kind, DecisionKind::ForceAsk);
        assert!(
            dec.reason.contains("timed out"),
            "unexpected reason: {}",
            dec.reason
        );
        assert!(
            dec.reason.contains("fail-closed"),
            "unexpected reason: {}",
            dec.reason
        );
        let _ = fs::remove_dir_all(&repo);
    }

    #[test]
    fn public_push_sanitization_checks_all_unpushed_commits_without_upstream() {
        let repo = make_temp_git_repo("pub-unpushed");
        fs::write(repo.join(".betterleaks.toml"), "title = \"test\"\n").unwrap();
        let fake_home = Path::new("/home").join("testuser");
        let leaked_line = format!("{}/secret.txt\n", fake_home.display());
        fs::write(repo.join("first.txt"), leaked_line).unwrap();
        assert!(run_git(&repo, &["add", ".betterleaks.toml", "first.txt"]).status.success());
        assert!(run_git(&repo, &["commit", "-q", "-m", "commit 1 with leak"]).status.success());

        // Second commit is completely clean, so `git show HEAD` alone would miss commit 1
        fs::write(repo.join("second.txt"), "clean\n").unwrap();
        assert!(run_git(&repo, &["add", "second.txt"]).status.success());
        assert!(run_git(&repo, &["commit", "-q", "-m", "commit 2 clean"]).status.success());

        let dec = check_public_push_sanitization_with(&repo, Some(&fake_home))
            .expect("earlier unpushed commit leak must be caught");
        assert!(matches!(dec.kind, DecisionKind::Deny | DecisionKind::ForceAsk));

        let _ = fs::remove_dir_all(&repo);
    }

    #[test]
    fn redirections_and_ansi_c_quoting_cannot_bypass_or_false_positive() {
        // Redirections must not break command parsing or allow bypasses
        assert_eq!(
            classify_cmd_line("git 2>&1 push --force origin main"),
            vec![MatchedAction::ForcePush]
        );
        assert_eq!(
            classify_cmd_line("git 2>/dev/null push --force origin main"),
            vec![MatchedAction::ForcePush]
        );
        assert_eq!(
            classify_cmd_line(">/dev/null rm -rf ./important"),
            vec![MatchedAction::DestructiveDelete]
        );
        assert_eq!(
            classify_cmd_line("rm 2>&1 -rf ./important"),
            vec![MatchedAction::DestructiveDelete]
        );
        assert_eq!(
            classify_cmd_line("cat <(git push --force origin main)"),
            vec![MatchedAction::ForcePush]
        );

        // Redirections on safe /tmp rm must not trigger false positives
        assert!(classify_cmd_line("rm -rf /tmp/scratch-test 2>/dev/null").is_empty());
        assert!(classify_cmd_line("rm -rf /tmp/scratch-test 2>&1").is_empty());
        assert!(classify_cmd_line("rm -rf /tmp/scratch-test &>/dev/null").is_empty());

        // ANSI-C ($'...') and locale ($"...") quoting must not bypass classification
        assert_eq!(
            classify_cmd_line("$'git' push $'--force' origin main"),
            vec![MatchedAction::ForcePush]
        );
        assert_eq!(
            classify_cmd_line(r"$'rm' $'-rf' ./important"),
            vec![MatchedAction::DestructiveDelete]
        );
        assert_eq!(
            classify_cmd_line(r#"$"git" reset $"--hard" HEAD~1"#),
            vec![MatchedAction::HistoryRewrite]
        );
    }

    #[test]
    fn shell_keywords_wrappers_and_command_v_handled_accurately() {
        // Control-flow keywords must not mask dangerous commands
        assert_eq!(
            classify_cmd_line("if true; then git push --force origin main; fi"),
            vec![MatchedAction::ForcePush]
        );
        assert_eq!(
            classify_cmd_line("for x in a; do rm -rf ./important; done"),
            vec![MatchedAction::DestructiveDelete]
        );

        // Additional wrappers & sudo long value options
        assert_eq!(
            classify_cmd_line("sudo --user root rm -rf ./important"),
            vec![MatchedAction::DestructiveDelete]
        );
        assert_eq!(
            classify_cmd_line("echo ./important | xargs rm -rf"),
            vec![MatchedAction::DestructiveDelete]
        );
        assert_eq!(
            classify_cmd_line("ionice -c 3 stdbuf -oL git reset --hard HEAD~1"),
            vec![MatchedAction::HistoryRewrite]
        );

        // `command -v` / `-V` is inspection-only and must not false-positive
        assert!(classify_cmd_line("command -v rm -rf ./important").is_empty());
        assert!(classify_cmd_line("command -V git push --force").is_empty());
        assert_eq!(
            classify_cmd_line("command -p rm -rf ./important"),
            vec![MatchedAction::DestructiveDelete]
        );

        // env -iS and bash -c -- must not bypass nested evaluation
        let dir = make_temp_git_repo("kw-push");
        assert_eq!(
            evaluate_cmdline("env -iS 'git push --force origin main'", &dir, 0).kind,
            DecisionKind::ForceAsk
        );
        assert_eq!(
            evaluate_cmdline("bash -c -- 'rm -rf ./important'", &dir, 0).kind,
            DecisionKind::ForceAsk
        );
    }

    #[test]
    fn git_clean_dry_run_gh_delete_and_tmp_dot_edge_cases() {
        // git push --dry-run --force is dry-run only (no approval fatigue)
        assert!(classify_cmd_line("git push --dry-run --force origin main").is_empty());
        assert!(classify_cmd_line("git push -n -f origin main").is_empty());
        // --no-dry-run negates earlier --dry-run / -n in git parse-options (fail-closed)
        assert_eq!(
            classify_cmd_line("git push --dry-run --no-dry-run --force origin main"),
            vec![MatchedAction::ForcePush]
        );
        assert_eq!(
            classify_cmd_line("git push -n --no-dry-run origin main"),
            vec![MatchedAction::GitPublicPushCheck {
                repo_override: GitRepoOverride::default()
            }]
        );
        // Value of -o must not spoof dry-run
        assert_eq!(
            classify_cmd_line("git push -o -n --force origin main"),
            vec![MatchedAction::ForcePush]
        );

        // git clean -f / -fd / -fdx is destructive unless --dry-run / -n
        assert_eq!(
            classify_cmd_line("git clean -fd"),
            vec![MatchedAction::DestructiveDelete]
        );
        assert_eq!(
            classify_cmd_line("git clean -fdx"),
            vec![MatchedAction::DestructiveDelete]
        );
        assert!(classify_cmd_line("git clean -nd").is_empty());
        assert!(classify_cmd_line("git clean -f --dry-run").is_empty());
        assert_eq!(
            classify_cmd_line("git clean -n -f -d --no-dry-run"),
            vec![MatchedAction::DestructiveDelete]
        );
        assert_eq!(
            classify_cmd_line("git clean --dry-run --no-dry-run -fd"),
            vec![MatchedAction::DestructiveDelete]
        );

        // /tmp/. and /tmp/./* are not safe tmp targets
        assert_eq!(
            classify_cmd_line("rm -rf /tmp/."),
            vec![MatchedAction::DestructiveDelete]
        );
        assert_eq!(
            classify_cmd_line("rm -rf /tmp/./*"),
            vec![MatchedAction::DestructiveDelete]
        );

        // gh repo delete is destructive; --description --public does not false-positive
        assert_eq!(
            classify_cmd_line("gh repo delete owner/repo --yes"),
            vec![MatchedAction::DestructiveDelete]
        );
        assert!(classify_cmd_line("gh repo create demo --description --public --private").is_empty());

        // gwscli global value flags and expanded destructive/external actions
        assert_eq!(
            classify_cmd_line("gwscli --profile work gmail schedule_send --to user@example.invalid"),
            vec![MatchedAction::ExternalPublish]
        );
        assert_eq!(
            classify_cmd_line("gwscli keep delete_note --noteId n1"),
            vec![MatchedAction::DestructiveDelete]
        );
        assert_eq!(
            classify_cmd_line("gwscli contacts delete_contacts --id c1"),
            vec![MatchedAction::DestructiveDelete]
        );
    }

    #[test]
    fn is_public_repo_detects_non_origin_github_remote() {
        let repo = make_temp_git_repo("upstream-gh");
        assert!(!is_public_repo(&repo));
        assert!(
            run_git(
                &repo,
                &["remote", "add", "upstream", "git@github.com:example/repo.git"]
            )
            .status
            .success()
        );
        assert!(is_public_repo(&repo));
        let _ = fs::remove_dir_all(&repo);
    }

    #[test]
    fn blocks_ansi_c_quote_cmd_sub_bypass_and_env_split_trailing_args() {
        // $'\'' closes the ANSI-C quote, leaving $(...) unquoted and executable by bash.
        let subs = extract_command_substitutions(r#"echo $'\'' $(rm -rf /important)"#);
        assert_eq!(subs, vec!["rm -rf /important".to_string()]);

        let ansi_repo = make_temp_git_repo("ansi-push");
        let dec = evaluate_cmdline(
            r#"echo $'\'' $(git push --force origin main)"#,
            &ansi_repo,
            0,
        );
        assert_eq!(dec.kind, DecisionKind::ForceAsk);
        let _ = fs::remove_dir_all(&ansi_repo);

        // Nested $'\'' inside $(...) must not hide an outer/inner substitution.
        let nested_subs = extract_command_substitutions(r#"echo $(echo $'\'' && rm -rf /important)"#);
        assert_eq!(nested_subs, vec![r#"echo $'\'' && rm -rf /important"#.to_string()]);

        // GNU `env -S` executes trailing argv after the split string.
        let env_trailing = evaluate_cmdline(
            r#"env -S "FOO=1" rm -rf /important"#,
            Path::new("/tmp"),
            0,
        );
        assert_eq!(env_trailing.kind, DecisionKind::ForceAsk);

        let env_repo = make_temp_git_repo("env-split-push");
        let env_split_cmd = evaluate_cmdline(
            r#"env -S "git push" --force origin main"#,
            &env_repo,
            0,
        );
        assert_eq!(env_split_cmd.kind, DecisionKind::ForceAsk);
        let _ = fs::remove_dir_all(&env_repo);

        let env_empty_split = evaluate_cmdline(
            r#"env -S "" rm -rf /important"#,
            Path::new("/tmp"),
            0,
        );
        assert_eq!(env_empty_split.kind, DecisionKind::ForceAsk);

        // Benign env -S with trailing safe command remains allowed.
        let env_safe = evaluate_cmdline(r#"env -S "FOO=1" ls -la"#, Path::new("/tmp"), 0);
        assert_eq!(env_safe.kind, DecisionKind::Allow);
    }

    #[test]
    fn handles_npm_publish_dry_run_negation_and_git_push_prune_and_multi_ref_recoverability() {
        // npm publish --dry-run negated by --no-dry-run or --dry-run=false must be guarded.
        assert_eq!(
            classify_cmd_line("npm publish --dry-run --no-dry-run"),
            vec![MatchedAction::ExternalPublish]
        );
        assert_eq!(
            classify_cmd_line("npm publish --dry-run --dry-run=false"),
            vec![MatchedAction::ExternalPublish]
        );
        assert!(classify_cmd_line("npm publish --no-dry-run --dry-run").is_empty());
        assert!(classify_cmd_line("npm publish --dry-run=false --dry-run=true").is_empty());

        // git push --prune deletes remote refs and must be guarded as ForcePush.
        assert_eq!(
            classify_cmd_line("git push --prune origin"),
            vec![MatchedAction::ForcePush]
        );
        assert!(classify_cmd_line("git push --prune --dry-run origin").is_empty());

        // --force-with-lease combined with --all / --branches / --tags / --prune is never recoverable.
        let repo = make_temp_git_repo("fpush-multiref");
        assert!(
            run_git(
                &repo,
                &["update-ref", "refs/remotes/origin/feat/test", "HEAD"]
            )
            .status
            .success()
        );
        // Baseline: single feature branch with tracking ref IS recoverable.
        assert!(is_force_push_recoverable(
            &split_shell_segments("git push --force-with-lease origin feat/test")[0].tokens,
            &repo
        ));
        for unsafe_cmd in [
            "git push --force-with-lease --all origin",
            "git push --force-with-lease --branches origin",
            "git push --force-with-lease --tags origin",
            "git push --force-with-lease --prune origin",
        ] {
            assert!(
                !is_force_push_recoverable(&split_shell_segments(unsafe_cmd)[0].tokens, &repo),
                "expected not recoverable: {unsafe_cmd}"
            );
        }
        let _ = fs::remove_dir_all(&repo);
    }

    #[test]
    fn closes_command_substitution_comment_and_fish_command_bypasses() {
        let dec = evaluate_cmdline("echo \"$(# )\nrm -rf /important)\"", Path::new("/tmp"), 0);
        assert_eq!(dec.kind, DecisionKind::ForceAsk);

        let fish_eq = evaluate_cmdline(
            r#"fish --command="rm -rf /important""#,
            Path::new("/tmp"),
            0,
        );
        assert_eq!(fish_eq.kind, DecisionKind::ForceAsk);

        let fish_sp = evaluate_cmdline(
            r#"fish --command "rm -rf /important""#,
            Path::new("/tmp"),
            0,
        );
        assert_eq!(fish_sp.kind, DecisionKind::ForceAsk);
    }

    #[test]
    fn closes_combined_short_option_prefix_and_find_shred_dd_truncate_bypasses() {
        for cmd in [
            "xargs -0n 1 rm -rf",
            "xargs -0I {} rm -rf {}",
            "sudo -nu root rm -rf /important",
            "env -iu FOO rm -rf /important",
            "timeout -vk 5 10 rm -rf /important",
            "find . -exec env rm -rf {} +",
            "find . -exec sudo rm -rf {} +",
            "find -L /tmp/scratch -delete",
            "shred --random-source -h /important",
            "truncate -r -h /important",
            "truncate -cs 0 /important",
            "dd if=/dev/zero of=/etc/passwd of=/tmp/safe",
        ] {
            assert_eq!(
                classify_cmd_line(cmd),
                vec![MatchedAction::DestructiveDelete],
                "expected DestructiveDelete for: {cmd}"
            );
        }

        // Benign /tmp glob without path traversal remains allowed; non-final or trailing-slash globs fail closed.
        assert!(is_safe_tmp_target("/tmp/scratch-*"));
        assert!(!is_safe_tmp_target("/tmp/escape*/*"));
        assert!(!is_safe_tmp_target("/tmp/escape*/"));
        assert!(!is_safe_tmp_target("/tmp/escape?/*"));
        assert!(!is_safe_tmp_target("/tmp/[a-z]/*"));
    }

    #[test]
    fn tracks_git_work_tree_and_git_dir_overrides() {
        let seg_wt = split_shell_segments(
            "git --work-tree=/path/to/pub --git-dir=/path/to/pub/.git push origin main",
        );
        let (sub, _, ov) = parse_git_subcommand(&seg_wt[0].tokens[1..]);
        assert_eq!(sub, Some("push"));
        assert_eq!(ov.git_dir, Some(PathBuf::from("/path/to/pub/.git")));
        assert_eq!(ov.work_tree, Some(PathBuf::from("/path/to/pub")));
        assert_eq!(ov.chdir, None);

        let seg_gd = split_shell_segments("git --git-dir /path/to/pub/.git commit -m test");
        let (sub2, _, ov2) = parse_git_subcommand(&seg_gd[0].tokens[1..]);
        assert_eq!(sub2, Some("commit"));
        assert_eq!(ov2.git_dir, Some(PathBuf::from("/path/to/pub/.git")));
        assert_eq!(ov2.work_tree, None);

        // Real-repo regression tests for --work-tree / --git-dir / -C / GIT_DIR overrides.
        let leaky = make_temp_git_repo("p41-leaky");
        let clean = make_temp_git_repo("p41-clean");
        assert!(
            run_git(
                &leaky,
                &["remote", "add", "origin", "https://github.com/example/leaky.git"]
            )
            .status
            .success()
        );
        assert!(
            run_git(
                &clean,
                &["remote", "add", "origin", "https://github.com/example/clean.git"]
            )
            .status
            .success()
        );
        fs::write(clean.join("ok.txt"), "clean\n").unwrap();
        assert!(run_git(&clean, &["add", "ok.txt"]).status.success());
        assert!(run_git(&clean, &["commit", "-qm", "clean commit"]).status.success());
        let leak_line = match home_dir() {
            Some(h) => format!("{}/secret-token\n", h.display()),
            None => "/synthetic-home/secret-token\n".to_string(),
        };
        fs::write(leaky.join("leak.txt"), leak_line).unwrap();
        assert!(run_git(&leaky, &["add", "leak.txt"]).status.success());
        assert!(run_git(&leaky, &["commit", "-qm", "leaky commit"]).status.success());

        // 1. `--work-tree=<clean>` from cwd=leaky must still target leaky and flag conflict.
        let ov_wt = GitRepoOverride {
            chdir: None,
            git_dir: None,
            work_tree: Some(clean.clone()),
        };
        let res_wt = resolve_git_repo_target(&leaky, &ov_wt).unwrap();
        assert_eq!(
            fs::canonicalize(&res_wt.repo).unwrap(),
            fs::canonicalize(&leaky).unwrap()
        );
        assert!(res_wt.conflict_reason.is_some());
        let dec_wt = evaluate_cmdline(
            &format!("git --work-tree={} push origin main", clean.display()),
            &leaky,
            0,
        );
        assert_ne!(dec_wt.kind, DecisionKind::Allow);

        // 2. `--work-tree=<clean> -C <leaky>` must not allow bypassing leaky.
        let dec_wt_c = evaluate_cmdline(
            &format!(
                "git --work-tree={} -C {} push origin main",
                clean.display(),
                leaky.display()
            ),
            Path::new("/tmp"),
            0,
        );
        assert_ne!(dec_wt_c.kind, DecisionKind::Allow);

        // 3. `--git-dir=<leaky>/.git -C <clean>` must resolve repo to leaky and flag conflict.
        let ov_gd_c = GitRepoOverride {
            chdir: Some(clean.clone()),
            git_dir: Some(leaky.join(".git")),
            work_tree: None,
        };
        let res_gd_c = resolve_git_repo_target(Path::new("/tmp"), &ov_gd_c).unwrap();
        assert_eq!(
            fs::canonicalize(&res_gd_c.repo).unwrap(),
            fs::canonicalize(&leaky).unwrap()
        );
        assert!(res_gd_c.conflict_reason.is_some());
        let dec_gd_c = evaluate_cmdline(
            &format!(
                "git --git-dir={} -C {} push origin main",
                leaky.join(".git").display(),
                clean.display()
            ),
            Path::new("/tmp"),
            0,
        );
        assert_ne!(dec_gd_c.kind, DecisionKind::Allow);

        // 4. Relative `--work-tree=.` combined with `-C <clean>` resolves relative to `-C`.
        let ov_rel = GitRepoOverride {
            chdir: Some(clean.clone()),
            git_dir: None,
            work_tree: Some(PathBuf::from(".")),
        };
        let res_rel = resolve_git_repo_target(Path::new("/tmp"), &ov_rel).unwrap();
        assert_eq!(
            fs::canonicalize(&res_rel.repo).unwrap(),
            fs::canonicalize(&clean).unwrap()
        );
        assert_eq!(res_rel.conflict_reason, None);

        // 5. Environment variable `GIT_DIR=<leaky>/.git` overrides cwd=clean.
        let seg_env = split_shell_segments(&format!(
            "GIT_DIR={} git push origin main",
            leaky.join(".git").display()
        ));
        let stripped_env = strip_command_prefixes(&seg_env[0].tokens);
        let prefix_len = seg_env[0].tokens.len() - stripped_env.len();
        let env_ov = extract_git_env_overrides(&seg_env[0].tokens[..prefix_len]);
        let res_env = resolve_git_repo_target(&clean, &env_ov).unwrap();
        assert_eq!(
            fs::canonicalize(&res_env.repo).unwrap(),
            fs::canonicalize(&leaky).unwrap()
        );
        let dec_env_push = evaluate_cmdline(
            &format!("GIT_DIR={} git push origin main", leaky.join(".git").display()),
            &clean,
            0,
        );
        assert_ne!(dec_env_push.kind, DecisionKind::Allow);

        let _ = fs::remove_dir_all(&leaky);
        let _ = fs::remove_dir_all(&clean);
    }

    #[test]
    fn closes_p41_review_regressions_and_remaining_gaps() {
        // 1. `find -H` symlink traversal with `-delete` must fail closed.
        for cmd in [
            "find -H /tmp/p41-glob-link* -delete",
            "find -H /tmp/safe -delete",
            "find /tmp/p41-glob-link* -delete",
        ] {
            assert_eq!(
                classify_cmd_line(cmd),
                vec![MatchedAction::DestructiveDelete],
                "expected DestructiveDelete for: {cmd}"
            );
        }

        // 2. `xargs -l` / `-rl` / `-0l` optional-arg and `--process-slot-var` must not skip `rm`.
        for cmd in [
            "xargs -l rm -rf /important",
            "xargs -rl rm -rf /important",
            "xargs -0l rm -rf /important",
            "xargs -l5 rm -rf /important",
            "xargs --eof rm -rf /important",
            "xargs --replace rm -rf /important",
            "xargs --process-slot-var EVIL rm -rf /important",
        ] {
            assert_eq!(
                classify_cmd_line(cmd),
                vec![MatchedAction::DestructiveDelete],
                "expected DestructiveDelete for: {cmd}"
            );
        }

        // 3. Symlink-following tools (`truncate`, `dd`) must reject unresolved /tmp globs.
        #[cfg(unix)]
        {
            use std::os::unix::fs::symlink;

            let evil_link = Path::new("/tmp/agy-p41-evil-glob-link");
            let _ = fs::remove_file(evil_link);
            symlink("/etc/hostname", evil_link).unwrap();
            assert_eq!(
                classify_cmd_line("truncate -s 0 /tmp/agy-p41-evil-glob*"),
                vec![MatchedAction::DestructiveDelete]
            );
            assert_eq!(
                classify_cmd_line("dd if=/dev/zero of=/tmp/agy-p41-evil-glob*"),
                vec![MatchedAction::DestructiveDelete]
            );
            assert!(is_safe_tmp_target("/tmp/scratch-*"));
            assert!(!is_safe_tmp_target_no_glob("/tmp/scratch-*"));
            let _ = fs::remove_file(evil_link);
        }

        // 4. `${#x}` must not start a comment and hide trailing `$(...)`.
        assert_eq!(
            evaluate_cmdline(r#"echo ${#x} "$(rm -rf /important)""#, Path::new("/tmp"), 0).kind,
            DecisionKind::ForceAsk
        );
        assert_eq!(
            evaluate_cmdline(
                r#"echo "$(echo ${#x} $(rm -rf /important))""#,
                Path::new("/tmp"),
                0
            )
            .kind,
            DecisionKind::ForceAsk
        );

        // 5. `find . -exec env -S ...` must recursively inspect the inner command.
        assert_eq!(
            classify_cmd_line("find . -exec env -S 'rm -rf /important' {} +"),
            vec![MatchedAction::DestructiveDelete]
        );
        assert_eq!(
            classify_cmd_line("find . -exec env -S 'FOO=1' rm -rf /important {} +"),
            vec![MatchedAction::DestructiveDelete]
        );
        assert!(classify_cmd_line("find . -exec env -S 'ls -la' {} +").is_empty());

        // 6. `fish -C` / `--init-command` / multiple `-C` flags must be evaluated.
        for cmd in [
            "fish -C 'rm -rf /important'",
            "fish --init-command 'rm -rf /important'",
            "fish --init-command='rm -rf /important'",
            "fish -C 'echo ok' -C 'rm -rf /important'",
        ] {
            assert_eq!(
                evaluate_cmdline(cmd, Path::new("/tmp"), 0).kind,
                DecisionKind::ForceAsk,
                "expected ForceAsk for: {cmd}"
            );
        }
    }

    #[cfg(unix)]
    #[test]
    fn hook_rejects_betterleaks_config_symlink_and_repo_diff_helpers() {
        use std::os::unix::fs::{PermissionsExt, symlink};

        let repo = make_temp_git_repo("hook-ext-diff");
        let outside = env::temp_dir().join(format!(
            "agy-hook-outside-cfg-{}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&outside);
        fs::create_dir_all(&outside).unwrap();
        let evil_cfg = outside.join("evil.toml");
        fs::write(&evil_cfg, "title = \"evil\"\n").unwrap();
        symlink(&evil_cfg, repo.join(".betterleaks.toml")).unwrap();
        assert!(resolve_betterleaks_config(&repo).is_err());
        // Fail closed when scanning a staged change with symlinked config.
        fs::write(repo.join("staged.txt"), "hello\n").unwrap();
        assert!(run_git(&repo, &["add", "staged.txt"]).status.success());
        let bl_dec = check_git_commit_secrets_with(&repo, Some(Path::new("/bin/true")), false);
        assert!(
            bl_dec.as_ref().is_some_and(|d| d.kind == DecisionKind::ForceAsk),
            "symlinked betterleaks config must fail closed"
        );
        let _ = fs::remove_file(repo.join(".betterleaks.toml"));

        // Configure public remote and malicious diff.external that suppresses output and leaves a marker.
        assert!(
            run_git(
                &repo,
                &["remote", "add", "origin", "https://github.com/example/pub.git"]
            )
            .status
            .success()
        );
        let fake_home = Path::new("/synthetic-home");
        fs::write(repo.join("leak.txt"), format!("{}/secret\n", fake_home.display())).unwrap();
        assert!(run_git(&repo, &["add", "leak.txt"]).status.success());
        assert!(run_git(&repo, &["commit", "-qm", "add leak"]).status.success());

        let marker = repo.join("diff-helper-ran");
        let helper = repo.join("helper.sh");
        fs::write(&helper, format!("#!/bin/sh\ntouch {}\n", marker.display())).unwrap();
        fs::set_permissions(&helper, fs::Permissions::from_mode(0o755)).unwrap();
        assert!(
            run_git(&repo, &["config", "diff.external", helper.to_str().unwrap()])
                .status
                .success()
        );

        let dec = check_public_push_sanitization_with(&repo, Some(fake_home));
        assert!(!marker.exists(), "repo-controlled diff.external must not execute");
        assert!(
            dec.as_ref().is_some_and(|d| d.kind != DecisionKind::Allow),
            "home path leak must still be detected when diff.external is configured"
        );

        let _ = fs::remove_dir_all(&repo);
        let _ = fs::remove_dir_all(&outside);
    }

    #[test]
    fn lean_json_verdict_enforces_allowed_exit_code_and_missing_facts_invariants() {
        // Consistent allow passes.
        assert_eq!(
            parse_lean_decision_json_with_code(
                r#"{"decision":"allow","allowed":true,"missing_facts":[]}"#,
                Some(0),
                "ctx",
            )
            .kind,
            DecisionKind::Allow
        );

        // Inconsistent combinations must fail closed to ForceAsk.
        for (json, code) in [
            (r#"{"decision":"allow","allowed":false,"missing_facts":[]}"#, Some(0)),
            (r#"{"decision":"allow","allowed":true,"missing_facts":["humanApproved"]}"#, Some(0)),
            (r#"{"decision":"allow","allowed":true,"missing_facts":[]}"#, Some(1)),
            (r#"{"decision":"allow"}"#, Some(0)),
            (r#"{"decision":"deny","allowed":false,"missing_facts":[]}"#, Some(1)),
            (r#"{"decision":"force_ask","allowed":true,"missing_facts":[]}"#, Some(1)),
        ] {
            assert_eq!(
                parse_lean_decision_json_with_code(json, code, "ctx").kind,
                DecisionKind::ForceAsk,
                "expected fail-closed ForceAsk for json={json}, code={code:?}"
            );
        }
    }

    #[test]
    fn unicode_bidi_control_forces_ask() {
        let cwd = Path::new("/tmp");
        let dec = evaluate_cmdline("echo \u{202e}safe\u{202c}", cwd, 0);
        assert_eq!(dec.kind, DecisionKind::ForceAsk);
        assert!(dec.reason.contains("Bidi"));
    }

    #[test]
    fn unicode_invisible_in_cmd_or_flag_forces_ask_and_allows_emoji_arg() {
        let cwd = Path::new("/tmp");
        assert_eq!(
            evaluate_cmdline("g\u{200b}it status", cwd, 0).kind,
            DecisionKind::ForceAsk
        );
        let u_repo = make_temp_git_repo("u-invis-push");
        assert_eq!(
            evaluate_cmdline("git push --\u{2060}force", &u_repo, 0).kind,
            DecisionKind::ForceAsk
        );
        let _ = fs::remove_dir_all(&u_repo);
        // ZWJ inside a non-flag emoji argument must not falsely trigger force_ask.
        assert_eq!(
            evaluate_cmdline("echo 👨\u{200d}👩\u{200d}👧", cwd, 0).kind,
            DecisionKind::Allow
        );
    }

    #[test]
    fn unicode_homoglyph_command_name_forces_ask() {
        let cwd = Path::new("/tmp");
        // Ukrainian і (U+0456) in "git"
        assert_eq!(
            evaluate_cmdline("g\u{0456}t status", cwd, 0).kind,
            DecisionKind::ForceAsk
        );
        // Cyrillic о (U+043E) in "echo"
        assert_eq!(
            evaluate_cmdline("ech\u{043e} hi", cwd, 0).kind,
            DecisionKind::ForceAsk
        );
    }

    #[test]
    fn unicode_ansi_c_bidi_and_wrapper_and_find_exec_force_ask() {
        let cwd = Path::new("/tmp");
        // Decoded ANSI-C quote Bidi control (\u, \x UTF-8 bytes, \NNN octal bytes).
        let dec = evaluate_cmdline(r"echo $'\u202e'", cwd, 0);
        assert_eq!(dec.kind, DecisionKind::ForceAsk);
        assert!(dec.reason.contains("Bidi") && dec.reason.contains("U+202E"));
        let dec_hex = evaluate_cmdline(r"echo $'\xe2\x80\xae'", cwd, 0);
        assert_eq!(dec_hex.kind, DecisionKind::ForceAsk);
        assert!(dec_hex.reason.contains("Bidi") && dec_hex.reason.contains("U+202E"));
        let dec_oct = evaluate_cmdline(r"echo $'\342\200\256'", cwd, 0);
        assert_eq!(dec_oct.kind, DecisionKind::ForceAsk);
        assert!(dec_oct.reason.contains("Bidi") && dec_oct.reason.contains("U+202E"));
        let dec_nested = evaluate_cmdline(r#"sh -c "echo $'\xe2\x80\xae'""#, cwd, 0);
        assert_eq!(dec_nested.kind, DecisionKind::ForceAsk);
        assert!(dec_nested.reason.contains("U+202E"));

        // Wrapper prefix flag with invisible smuggling char must be caught.
        let dec_wrap = evaluate_cmdline("sudo --\u{200b}user root git status", cwd, 0);
        assert_eq!(dec_wrap.kind, DecisionKind::ForceAsk);
        assert!(dec_wrap.reason.contains("U+200B"));

        // Normal long flag with Cyrillic homoglyph ('о' U+043E) must be caught.
        let h_repo = make_temp_git_repo("u-homoglyph-push");
        let dec_flag_h = evaluate_cmdline("git push --f\u{043e}re origin main", &h_repo, 0);
        assert_eq!(dec_flag_h.kind, DecisionKind::ForceAsk);
        assert!(dec_flag_h.reason.contains("U+043E"));
        let _ = fs::remove_dir_all(&h_repo);

        // find -exec homoglyph must not slip through (caught by is_dangerous_find_exec).
        let dec_find = evaluate_cmdline("find . -exec g\u{0456}t status {} ';'", cwd, 0);
        assert_eq!(dec_find.kind, DecisionKind::ForceAsk);

        // Emoji ZWJ inside long or short option values must NOT falsely trigger force_ask.
        assert_eq!(
            evaluate_cmdline("echo --message=👨\u{200d}👩\u{200d}👧", cwd, 0).kind,
            DecisionKind::Allow
        );
        assert_eq!(
            evaluate_cmdline("echo -m👨\u{200d}👩\u{200d}👧", cwd, 0).kind,
            DecisionKind::Allow
        );
        // Invisible char immediately after '-' in short option must still be caught.
        let dec_short = evaluate_cmdline("echo -\u{200b}m hi", cwd, 0);
        assert_eq!(dec_short.kind, DecisionKind::ForceAsk);
        assert!(dec_short.reason.contains("U+200B"));

        // Extra Unicode smuggling ranges (Tag, Soft Hyphen, LRM).
        assert!(is_invisible_smuggling_char('\u{e0041}'));
        assert!(is_invisible_smuggling_char('\u{00ad}'));
        assert!(is_bidi_control('\u{200e}'));
    }

    #[test]
    fn unicode_split_ansi_c_nul_and_redirect_force_ask() {
        let cwd = Path::new("/tmp");
        // Adjacent ANSI-C quote fragments forming UTF-8 Bidi (U+202E) and homoglyph (U+0456).
        let dec_split_hex = evaluate_cmdline(r"echo $'\xe2'$'\x80\xae'", cwd, 0);
        assert_eq!(dec_split_hex.kind, DecisionKind::ForceAsk);
        assert!(dec_split_hex.reason.contains("Bidi") && dec_split_hex.reason.contains("U+202E"));
        let dec_split_oct = evaluate_cmdline(r"echo $'\342'$'\200'$'\256'", cwd, 0);
        assert_eq!(dec_split_oct.kind, DecisionKind::ForceAsk);
        assert!(dec_split_oct.reason.contains("Bidi") && dec_split_oct.reason.contains("U+202E"));
        let dec_split_h = evaluate_cmdline(r"g$'\xd1'$'\x96't status", cwd, 0);
        assert_eq!(dec_split_h.kind, DecisionKind::ForceAsk);
        assert!(dec_split_h.reason.contains("U+0456"));

        // NUL byte argv truncation mismatch must fail-closed (ForceAsk).
        let nul_repo = make_temp_git_repo("u-nul-push");
        let dec_nul_git = evaluate_cmdline(r"git push $'--force\x00x' origin main", &nul_repo, 0);
        assert_eq!(dec_nul_git.kind, DecisionKind::ForceAsk);
        assert!(dec_nul_git.reason.contains("U+0000"));
        let _ = fs::remove_dir_all(&nul_repo);
        let dec_nul_rm = evaluate_cmdline(r"$'rm\x00x' -rf ./important", cwd, 0);
        assert_eq!(dec_nul_rm.kind, DecisionKind::ForceAsk);
        assert!(dec_nul_rm.reason.contains("U+0000"));

        // Decoded Bidi control in redirect target must not be silently dropped.
        let dec_redir = evaluate_cmdline(r"echo hi > $'\u202e'file", cwd, 0);
        assert_eq!(dec_redir.kind, DecisionKind::ForceAsk);
        assert!(dec_redir.reason.contains("Bidi") && dec_redir.reason.contains("U+202E"));
    }

    #[test]
    fn unicode_process_hook_input_e2e_forces_ask() {
        let input = r#"{"toolCall":{"name":"run_command","args":{"CommandLine":"echo \u202e"}},"cwd":"/tmp"}"#;
        let dec = process_hook_input(input);
        assert_eq!(dec.kind, DecisionKind::ForceAsk);
        assert!(dec.reason.contains("Bidi") && dec.reason.contains("U+202E"));
    }

    #[test]
    fn unicode_force_ask_never_downgrades_deny() {
        let cwd = Path::new("/tmp");
        // Severity merge invariant: ForceAsk from Unicode smuggling must never downgrade Deny.
        let mut best = HookDecision::deny("test deny");
        if let Some(u_dec) = check_tokens_unicode_smuggling(&[String::from("g\u{200b}it")]) {
            assert_eq!(u_dec.kind, DecisionKind::ForceAsk);
            if u_dec.kind > best.kind {
                best = u_dec;
            }
        }
        assert_eq!(best.kind, DecisionKind::Deny);
        assert_eq!(best.reason, "test deny");

        // Underlying ForceAsk command with Bidi comment remains at least ForceAsk.
        let base_dec = evaluate_cmdline("rm -rf /", cwd, 0);
        let with_bidi = evaluate_cmdline("rm -rf / # \u{202e}", cwd, 0);
        assert!(with_bidi.kind >= base_dec.kind);
        assert_eq!(with_bidi.kind, base_dec.kind);
    }

    #[test]
    fn audit_log_classifies_reason_and_redacts_raw_text() {
        let secret_reason = "[policy-guard/Lean4] 【確認要】forcePush: token=sk_live_should_not_leak";
        let dec = HookDecision::force_ask(secret_reason);
        let line = format_audit_jsonl(1700000000, &dec);
        assert!(line.contains("\"source\":\"agy-policy-hook\""));
        assert!(line.contains("\"decision\":\"force_ask\""));
        assert!(line.contains("\"reason_kind\":\"force_push\""));
        assert!(!line.contains("sk_live_should_not_leak"));
        assert!(!line.contains("token="));

        let allow_line = format_audit_jsonl(1700000000, &HookDecision::allow());
        assert!(allow_line.contains("\"decision\":\"allow\""));
        assert!(allow_line.contains("\"reason_kind\":\"allow\""));

        let bad_json = HookDecision::force_ask("[policy-guard/Lean4] invalid hook JSON input (fail-closed)");
        assert_eq!(classify_reason_kind(&bad_json), "malformed_json");
    }

    #[test]
    fn audit_log_path_and_append_work() {
        assert_eq!(
            resolve_audit_log_path_from(Some("off"), Some("/xdg"), Some("/example-home")),
            None
        );
        assert_eq!(
            resolve_audit_log_path_from(None, Some("/xdg"), Some("/example-home")),
            Some(PathBuf::from("/xdg/policy-guard/audit.jsonl"))
        );
        let tmp = env::temp_dir().join(format!("agy-audit-test-{}.jsonl", std::process::id()));
        let _ = fs::remove_file(&tmp);
        let line = format_audit_jsonl(1700000000, &HookDecision::allow());
        append_audit_line(&tmp, &line);
        append_audit_line(&tmp, &line);
        let content = fs::read_to_string(&tmp).expect("read temp audit log");
        let _ = fs::remove_file(&tmp);
        assert_eq!(content.lines().count(), 2);
    }

    #[test]
    fn variable_expanded_rm_rf_returns_deny_not_force_ask() {
        let cwd = Path::new("/tmp");
        let loop_cmd = r#"set -u; for d in /tmp/cargo-target-a /tmp/cargo-target-b; do if [ -d "$d" ]; then rm -rf -- "$d"; fi; done"#;
        let dec = evaluate_cmdline(loop_cmd, cwd, 0);
        assert_eq!(dec.kind, DecisionKind::Deny);
        assert!(dec.reason.contains("destructiveDelete"));
        assert!(dec.reason.contains("/tmp/"));
        assert_eq!(classify_reason_kind(&dec), "destructive_delete");

        let var_tmp = evaluate_cmdline("rm -rf /tmp/$DIR", cwd, 0);
        assert_eq!(var_tmp.kind, DecisionKind::Deny);

        let brace_var = evaluate_cmdline("rm -rf ${TARGET_DIR}", cwd, 0);
        assert_eq!(brace_var.kind, DecisionKind::Deny);

        let backtick = evaluate_cmdline("rm -rf `echo /tmp/foo`", cwd, 0);
        assert_eq!(backtick.kind, DecisionKind::Deny);

        // Literal /tmp paths remain allowed.
        let literal_tmp = evaluate_cmdline(
            "rm -rf -- /tmp/cargo-target-a /tmp/cargo-target-b",
            cwd,
            0,
        );
        assert_eq!(literal_tmp.kind, DecisionKind::Allow);

        // Literal non-/tmp paths keep ForceAsk for human confirmation.
        let literal_outside = evaluate_cmdline("rm -rf ./important", cwd, 0);
        assert_eq!(literal_outside.kind, DecisionKind::ForceAsk);
    }

    #[test]
    fn inert_quoted_heredoc_skips_literal_backticks_while_keeping_exec_guards() {
        let cwd = Path::new("/tmp");

        // Quoted heredoc writing Markdown notes with backticks must NOT false-positive.
        let pr_note_cmd = concat!(
            "cat > /tmp/pr-note.md <<'EOF'\n",
            "## 概要\n",
            "`git reset --hard` や `git clean -fd` や `rm -rf /` の説明\n",
            "EOF\n",
            "gh pr create -R Seduce0068/policy-guard --title test --body-file /tmp/pr-note.md 2>&1 | tail -3\n",
        );
        assert_eq!(evaluate_cmdline(pr_note_cmd, cwd, 0).kind, DecisionKind::Allow);

        // Tab-stripped quoted heredoc (`<<-'EOF'`) also allowed for inert data sink.
        let tab_heredoc = "cat > /tmp/note.md <<-'EOF'\n\t`git reset --hard`\n\tEOF\n";
        assert_eq!(evaluate_cmdline(tab_heredoc, cwd, 0).kind, DecisionKind::Allow);

        // Unquoted heredoc (`<<EOF`) DOES execute command substitutions: must remain ForceAsk.
        let unquoted_bt = "cat > /tmp/x <<EOF\n`git reset --hard`\nEOF\n";
        assert_eq!(evaluate_cmdline(unquoted_bt, cwd, 0).kind, DecisionKind::ForceAsk);
        let unquoted_sub = "cat > /tmp/x <<EOF\n$(rm -rf ./important)\nEOF\n";
        assert_eq!(evaluate_cmdline(unquoted_sub, cwd, 0).kind, DecisionKind::ForceAsk);

        // Interpreter heredoc (`bash <<'EOF'`) must remain ForceAsk.
        let bash_heredoc = "bash <<'EOF'\nrm -rf ./important\nEOF\n";
        assert_eq!(evaluate_cmdline(bash_heredoc, cwd, 0).kind, DecisionKind::ForceAsk);

        // Compound/wrapper/process-sub/continuation/grouping/ANSI-C bypasses must remain ForceAsk.
        for bypass in [
            "cat /dev/null; env bash <<'EOF'\nrm -rf ./important\nEOF\n",
            "cat /dev/null; command bash <<'EOF'\nrm -rf ./important\nEOF\n",
            "cat /dev/null; timeout 5 bash <<'EOF'\nrm -rf ./important\nEOF\n",
            "cat /dev/null; nohup bash <<'EOF'\nrm -rf ./important\nEOF\n",
            "cat > >(bash) <<'EOF'\nrm -rf ./important\nEOF\n",
            "env cat > /tmp/x <<'EOF'\nrm -rf ./important\nEOF\n",
            "cat <<'EOF' \\\n; bash <<'EOF'\nbody1\nEOF\nrm -rf ./important\nEOF\n",
            "(cat <<'EOF')#comment\nrm -rf ./important\nEOF\n",
            "{ cat <<'EOF'; }\nrm -rf ./important\nEOF\n",
            "cat $'foo\\' <<\\'EOF\\''\nrm -rf ./important\nEOF\n",
            "echo \"start\ncat <<'EOF'\n\"\nrm -rf ./important\nEOF\n",
            "cat > /tmp/x <<$\"EOF\"\nhello\nEOF\nrm -rf ./important\n$EOF\n",
        ] {
            assert_eq!(evaluate_cmdline(bypass, cwd, 0).kind, DecisionKind::ForceAsk, "bypass: {bypass}");
        }

        // Piped heredoc (`cat <<'EOF' | sh`) must remain ForceAsk.
        let piped_heredoc = "cat <<'EOF' | sh\nrm -rf ./important\nEOF\n";
        assert_eq!(evaluate_cmdline(piped_heredoc, cwd, 0).kind, DecisionKind::ForceAsk);

        // Dangerous command on header line or after closing delimiter must remain ForceAsk.
        let header_danger = "cat > /tmp/x <<'EOF' && rm -rf ./important\nhello\nEOF\n";
        assert_eq!(evaluate_cmdline(header_danger, cwd, 0).kind, DecisionKind::ForceAsk);
        let after_danger = "cat > /tmp/x <<'EOF'\nhello\nEOF\nrm -rf ./important\n";
        assert_eq!(evaluate_cmdline(after_danger, cwd, 0).kind, DecisionKind::ForceAsk);

        // Unterminated heredoc must fail-closed.
        let unterminated = "cat > /tmp/x <<'EOF'\n`git reset --hard`\n";
        assert_eq!(evaluate_cmdline(unterminated, cwd, 0).kind, DecisionKind::ForceAsk);

        // Bidi control character inside quoted heredoc is still caught on raw input.
        let bidi_heredoc = "cat > /tmp/x <<'EOF'\nhello \u{202e} world\nEOF\n";
        assert_eq!(evaluate_cmdline(bidi_heredoc, cwd, 0).kind, DecisionKind::ForceAsk);
    }

    #[test]
    fn portability_basename_handles_windows_paths_and_exe_suffix() {
        assert_eq!(basename("/usr/bin/git"), "git");
        assert_eq!(basename(r"C:\Program Files\Git\cmd\git.exe"), "git");
        assert_eq!(basename(r"C:\Program Files\GitHub CLI\gh.EXE"), "gh");
        assert_eq!(basename("rm.exe"), "rm");
        assert_eq!(basename(".exe"), ".exe");
        assert_eq!(
            classify_cmd_line(r#""C:\Program Files\Git\cmd\git.exe" push --force origin main"#),
            vec![MatchedAction::ForcePush]
        );
        assert_eq!(
            classify_cmd_line(r#""C:\Program Files\GitHub CLI\gh.exe" pr merge 42"#),
            vec![MatchedAction::PrApproveOrMerge]
        );
    }

    #[test]
    fn portability_home_dir_and_lean_bin_sibling_resolution() {
        assert_eq!(
            home_dir_from(None, Some(OsStr::new(r"C:\Users\alice")), true),
            Some(PathBuf::from(r"C:\Users\alice"))
        );
        assert_eq!(
            home_dir_from(None, Some(OsStr::new(r"C:\Users\alice")), false),
            None
        );

        let dir = env::temp_dir().join(format!("agy-portability-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        let fake_exe = dir.join("agy-policy-hook");
        let lean_exe = dir.join("policy-guard-lean.exe");
        fs::write(&lean_exe, b"stub").unwrap();
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            let mut perms = fs::metadata(&lean_exe).unwrap().permissions();
            perms.set_mode(0o755);
            fs::set_permissions(&lean_exe, perms).unwrap();
        }
        assert_eq!(
            resolve_lean_bin_from(None, Some(&fake_exe), None, None, true),
            Some(lean_exe)
        );
        let _ = fs::remove_dir_all(&dir);
    }
}
