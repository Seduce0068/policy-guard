#!/usr/bin/env rust-script
// SPDX-License-Identifier: AGPL-3.0-or-later
//! Policy guardrail wrapper around the Lean 4 formal verifier (`policy-guard-lean`).
//!
//! Collects deterministic facts from a target repository (`betterleaks` secret scan,
//! `git diff` sanitization & test-file checks) combined with explicit CLI flags,
//! delegates policy evaluation to the compiled Lean 4 binary, and emits JSON
//! including execution latency.
//!
//! ```cargo
//! [package]
//! edition = "2024"
//! ```

#![forbid(unsafe_code)]
#![deny(warnings)]

use std::env;
use std::ffi::OsStr;
use std::fs::{self, File, OpenOptions};
use std::io::{Read, Write};

const MAX_UNTRACKED_FILE_BYTES: u64 = 1_048_576;
const MAX_TOTAL_UNTRACKED_BYTES: u64 = 16 * 1_048_576;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};
use std::time::{Instant, SystemTime, UNIX_EPOCH};

#[derive(Default, Debug, Clone)]
struct CliConfig {
    action: Option<String>,
    repo: Option<PathBuf>,
    lean_bin: Option<PathBuf>,
    repo_is_public: bool,
    betterleaks_passed_flag: bool,
    sanitized_passed_flag: bool,
    author_anonymous: bool,
    tests_passed: bool,
    test_files_changed_flag: bool,
    expectations_intact: bool,
    human_approved: bool,
    recoverable: bool,
    executor_harness: Option<String>,
    pr_author_harness: Option<String>,
    contributor_harnesses: Vec<String>,
    extra_allowed_harnesses: Vec<String>,
    review_covers_head: bool,
    creator_preflight_project: bool,
    masters_path_target: bool,
    help: bool,
}

#[derive(Default, Debug, Clone)]
struct CollectedFacts {
    repo_is_public: bool,
    betterleaks_passed: bool,
    sanitized_passed: bool,
    author_anonymous: bool,
    tests_passed: bool,
    test_files_changed: bool,
    expectations_intact: bool,
    human_approved: bool,
    recoverable: bool,
    executor_harness: Option<String>,
    contributor_harnesses: Vec<String>,
    review_covers_head: bool,
    creator_preflight_project: bool,
    masters_path_target: bool,
    notes: Vec<String>,
}

fn print_usage() {
    println!(
        "\
Usage: policy-guard --action <name> [options]

Actions:
  commitPush, forcePush, historyRewrite, deploy, externalPublish,
  destructiveDelete, secretExport, paidAction, mcpAdd, mcpReduce, readOnly,
  prApproveOrMerge, publicPushSanitization, creatorMasterWrite

Options:
  --action <name>          Action to evaluate (required)
  --repo <path>            Repository path for deterministic scans
  --lean-bin <path>        Override path to policy-guard-lean binary
  --public                 Mark target repository as public
  --betterleaks-passed     Assert secret scan passed
  --sanitized-passed       Assert sanitization scan passed
  --author-anonymous       Assert git author/committer is anonymized
  --tests-passed           Assert test suite passed
  --test-files-changed     Assert test files were modified
  --expectations-intact    Assert test expectations/assertions were not weakened
  --human-approved         Assert explicit human approval is present
  --recoverable            Caller-attested: assert action was verified as mechanically recoverable
  --executor-harness <name>  Executing harness: dsh|agy|opencode|gemini|human|claude|bot
  --pr-author-harness <name> PR author harness (added to contributor set)
  --contributor-harness <name> Repeatable canonical contributor harness
  --extra-allowed-harnesses <csv> Optional extra harness tokens (e.g. copilot)
  --review-covers-head     Assert review coverage matches current HEAD
  --creator-preflight-project  Assert target project has creator-preflight marker
  --masters-path-target    Assert protected masters/ path is targeted
  -h, --help               Show this help message"
    );
}

fn parse_args<I>(args: I) -> Result<CliConfig, String>
where
    I: IntoIterator<Item = String>,
{
    let mut cfg = CliConfig::default();
    let mut raw_executor: Option<String> = None;
    let mut raw_pr_author: Option<String> = None;
    let mut raw_contributors: Vec<String> = Vec::new();
    let mut extra_flag_seen = false;
    let mut iter = args.into_iter();
    while let Some(arg) = iter.next() {
        match arg.as_str() {
            "-h" | "--help" => {
                cfg.help = true;
                return Ok(cfg);
            }
            "--action" => {
                if cfg.action.is_some() {
                    return Err("duplicate --action flag".to_string());
                }
                let val = iter
                    .next()
                    .ok_or_else(|| "missing value for --action".to_string())?;
                cfg.action = Some(val);
            }
            "--repo" => {
                if cfg.repo.is_some() {
                    return Err("duplicate --repo flag".to_string());
                }
                let val = iter
                    .next()
                    .ok_or_else(|| "missing value for --repo".to_string())?;
                cfg.repo = Some(PathBuf::from(val));
            }
            "--lean-bin" => {
                if cfg.lean_bin.is_some() {
                    return Err("duplicate --lean-bin flag".to_string());
                }
                let val = iter
                    .next()
                    .ok_or_else(|| "missing value for --lean-bin".to_string())?;
                cfg.lean_bin = Some(PathBuf::from(val));
            }
            "--public" => cfg.repo_is_public = true,
            "--betterleaks-passed" => cfg.betterleaks_passed_flag = true,
            "--sanitized-passed" => cfg.sanitized_passed_flag = true,
            "--author-anonymous" => cfg.author_anonymous = true,
            "--tests-passed" => cfg.tests_passed = true,
            "--test-files-changed" => cfg.test_files_changed_flag = true,
            "--expectations-intact" => cfg.expectations_intact = true,
            "--human-approved" => cfg.human_approved = true,
            "--different-harness" => {
                return Err(
                    "--different-harness is removed; use --executor-harness and \
                     --contributor-harness/--pr-author-harness"
                        .to_string(),
                );
            }
            "--recoverable" => cfg.recoverable = true,
            "--executor-harness" => {
                if raw_executor.is_some() {
                    return Err("duplicate --executor-harness flag".to_string());
                }
                let val = iter
                    .next()
                    .ok_or_else(|| "missing value for --executor-harness".to_string())?;
                raw_executor = Some(val);
            }
            "--pr-author-harness" => {
                if raw_pr_author.is_some() {
                    return Err("duplicate --pr-author-harness flag".to_string());
                }
                let val = iter
                    .next()
                    .ok_or_else(|| "missing value for --pr-author-harness".to_string())?;
                raw_pr_author = Some(val);
            }
            "--contributor-harness" => {
                let val = iter
                    .next()
                    .ok_or_else(|| "missing value for --contributor-harness".to_string())?;
                raw_contributors.push(val);
            }
            "--extra-allowed-harnesses" => {
                if extra_flag_seen {
                    return Err("duplicate --extra-allowed-harnesses flag".to_string());
                }
                extra_flag_seen = true;
                let val = iter
                    .next()
                    .ok_or_else(|| "missing value for --extra-allowed-harnesses".to_string())?;
                if val.starts_with('-') {
                    return Err(format!(
                        "invalid --extra-allowed-harnesses value '{val}'; value must not start with '-'"
                    ));
                }
                for token in parse_extra_allowed_harnesses(&val)? {
                    if !cfg.extra_allowed_harnesses.contains(&token) {
                        cfg.extra_allowed_harnesses.push(token);
                    }
                }
            }
            "--review-covers-head" => cfg.review_covers_head = true,
            "--creator-preflight-project" => cfg.creator_preflight_project = true,
            "--masters-path-target" => cfg.masters_path_target = true,
            other => return Err(format!("unknown argument: {other}")),
        }
    }
    if let Some(val) = raw_executor {
        cfg.executor_harness = Some(parse_harness_with_extras(
            &val,
            &cfg.extra_allowed_harnesses,
        )?);
    }
    if let Some(val) = raw_pr_author {
        cfg.pr_author_harness = Some(parse_harness_with_extras(
            &val,
            &cfg.extra_allowed_harnesses,
        )?);
    }
    for val in raw_contributors {
        cfg.contributor_harnesses.push(parse_harness_with_extras(
            &val,
            &cfg.extra_allowed_harnesses,
        )?);
    }
    Ok(cfg)
}

fn home_dir_from(
    home: Option<&OsStr>,
    userprofile: Option<&OsStr>,
    is_windows: bool,
) -> Option<PathBuf> {
    if let Some(v) = home.filter(|v| !v.is_empty()) {
        return Some(PathBuf::from(v));
    }
    if is_windows {
        if let Some(v) = userprofile.filter(|v| !v.is_empty()) {
            return Some(PathBuf::from(v));
        }
    }
    None
}

fn home_dir() -> Option<PathBuf> {
    let home = env::var_os("HOME");
    let userprofile = env::var_os("USERPROFILE");
    home_dir_from(home.as_deref(), userprofile.as_deref(), cfg!(windows))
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
    fs::metadata(path)
        .map(|meta| meta.is_file())
        .unwrap_or(false)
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

fn find_in_path_from(
    bin_name: &str,
    path_var: Option<&OsStr>,
    is_windows: bool,
) -> Option<PathBuf> {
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

fn resolve_lean_bin_from(
    override_path: Option<&PathBuf>,
    env_bin: Option<&OsStr>,
    current_exe: Option<&Path>,
    path_var: Option<&OsStr>,
    home: Option<&Path>,
    is_windows: bool,
) -> Result<PathBuf, String> {
    if let Some(p) = override_path {
        if is_executable_file(p) {
            return Ok(p.clone());
        }
        return Err(format!(
            "--lean-bin path does not exist or is not executable: {}",
            p.display()
        ));
    }

    if let Some(env_p) = env_bin.filter(|v| !v.is_empty()) {
        let p = PathBuf::from(env_p);
        if is_executable_file(&p) {
            return Ok(p);
        }
    }

    if let Some(exe_dir) = current_exe.and_then(Path::parent) {
        if let Some(sibling) = find_executable_in_dir_with(exe_dir, "policy-guard-lean", is_windows)
        {
            return Ok(sibling);
        }
    }

    if let Some(in_path) = find_in_path_from("policy-guard-lean", path_var, is_windows) {
        return Ok(in_path);
    }

    if let Some(home) = home {
        if let Some(local_bin) = find_executable_in_dir_with(
            &home.join(".local").join("bin"),
            "policy-guard-lean",
            is_windows,
        ) {
            return Ok(local_bin);
        }
    }

    Err(
        "could not locate policy-guard-lean; build with `lake build` or set POLICY_GUARD_LEAN_BIN"
            .to_string(),
    )
}

fn resolve_lean_bin(override_path: Option<&PathBuf>) -> Result<PathBuf, String> {
    let env_bin = env::var_os("POLICY_GUARD_LEAN_BIN");
    let current_exe = env::current_exe().ok();
    let path_var = env::var_os("PATH");
    let home = home_dir();
    resolve_lean_bin_from(
        override_path,
        env_bin.as_deref(),
        current_exe.as_deref(),
        path_var.as_deref(),
        home.as_deref(),
        cfg!(windows),
    )
}

fn resolve_betterleaks_in_home(home: &Path) -> Option<PathBuf> {
    if let Some(local_bin) = find_executable_in_dir(&home.join(".local").join("bin"), "betterleaks")
    {
        return Some(local_bin);
    }
    let go_root = home
        .join(".local")
        .join("share")
        .join("mise")
        .join("installs")
        .join("go");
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

#[cfg(unix)]
fn path_from_git_bytes(raw: &[u8]) -> Option<PathBuf> {
    use std::os::unix::ffi::OsStrExt;
    Some(PathBuf::from(OsStr::from_bytes(raw)))
}

#[cfg(not(unix))]
fn path_from_git_bytes(raw: &[u8]) -> Option<PathBuf> {
    std::str::from_utf8(raw).ok().map(PathBuf::from)
}

fn resolve_betterleaks_bin() -> Option<PathBuf> {
    if let Some(in_path) = find_in_path("betterleaks") {
        return Some(in_path);
    }
    home_dir().and_then(|home| resolve_betterleaks_in_home(&home))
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
            Err(err) if err.kind() == std::io::ErrorKind::NotFound => continue,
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

fn run_bl_cmd(
    bin: &Path,
    repo: &Path,
    cfg: Option<&Path>,
    mode_args: &[&str],
    targets: &[&OsStr],
    label: &str,
    notes: &mut Vec<String>,
) -> bool {
    let mut cmd = Command::new(bin);
    cmd.current_dir(repo).args(mode_args).args([
        "--no-banner",
        "--log-level",
        "error",
        "--exit-code",
        "1",
    ]);
    if let Some(cfg_path) = cfg {
        cmd.arg("--config").arg(cfg_path);
    }
    cmd.arg("-i").arg(repo).args(targets);

    match cmd.output() {
        Ok(out) if out.status.success() => true,
        Ok(out) => {
            let stderr = String::from_utf8_lossy(&out.stderr).trim().to_string();
            let code = out.status.code().unwrap_or(2);
            if stderr.is_empty() && code == 1 {
                notes.push(format!(
                    "betterleaks ({label}) detected potential secret(s)"
                ));
            } else if stderr.is_empty() {
                notes.push(format!(
                    "betterleaks ({label}) failed with exit code {code}"
                ));
            } else {
                notes.push(format!("betterleaks ({label}) failed: {stderr}"));
            }
            false
        }
        Err(err) => {
            notes.push(format!("failed to execute betterleaks ({label}): {err}"));
            false
        }
    }
}

fn git_diff_has_changes(
    repo: &Path,
    args: &[&str],
    label: &str,
    notes: &mut Vec<String>,
) -> Result<bool, ()> {
    match run_git(repo, args) {
        Ok(out) => match out.status.code() {
            Some(0) => Ok(false),
            Some(1) => Ok(true),
            other => {
                let stderr = String::from_utf8_lossy(&out.stderr).trim().to_string();
                notes.push(format!("git {label} failed (code {:?}): {stderr}", other));
                Err(())
            }
        },
        Err(err) => {
            notes.push(err);
            Err(())
        }
    }
}

fn collect_untracked_files(repo: &Path, notes: &mut Vec<String>) -> Option<Vec<PathBuf>> {
    let out = match run_git(repo, &["ls-files", "--others", "--exclude-standard", "-z"]) {
        Ok(o) if o.status.success() => o,
        Ok(o) => {
            notes.push(format!(
                "git ls-files untracked failed: {}",
                String::from_utf8_lossy(&o.stderr).trim()
            ));
            return None;
        }
        Err(err) => {
            notes.push(err);
            return None;
        }
    };

    let mut files = Vec::new();
    for raw in out.stdout.split(|&b| b == 0) {
        if raw.is_empty() {
            continue;
        }
        let Some(rel) = path_from_git_bytes(raw) else {
            notes.push("non-UTF-8 untracked path cannot be scanned; failing closed".to_string());
            return None;
        };
        let full = repo.join(&rel);
        if fs::symlink_metadata(&full).is_ok_and(|m| m.is_file()) {
            files.push(Path::new(".").join(&rel));
        }
    }
    Some(files)
}

fn run_betterleaks(repo: &Path, notes: &mut Vec<String>) -> bool {
    let Some(bin) = resolve_betterleaks_bin() else {
        notes.push("betterleaks binary not found".to_string());
        return false;
    };
    let cfg = match resolve_betterleaks_config(repo) {
        Ok(cfg) => cfg,
        Err(reason) => {
            notes.push(reason);
            return false;
        }
    };

    let is_git_repo = run_git(repo, &["rev-parse", "--is-inside-work-tree"])
        .is_ok_and(|o| o.status.success() && String::from_utf8_lossy(&o.stdout).trim() == "true");

    if !is_git_repo {
        return run_bl_cmd(
            &bin,
            repo,
            cfg.as_deref(),
            &["dir"],
            &[OsStr::new(".")],
            "dir",
            notes,
        );
    }

    let has_head =
        run_git(repo, &["rev-parse", "--verify", "HEAD"]).is_ok_and(|o| o.status.success());
    if has_head
        && !run_bl_cmd(
            &bin,
            repo,
            cfg.as_deref(),
            &["git"],
            &[OsStr::new(".")],
            "git-history",
            notes,
        )
    {
        return false;
    }

    let Ok(staged_changed) = git_diff_has_changes(
        repo,
        &[
            "diff",
            "--no-ext-diff",
            "--no-textconv",
            "--cached",
            "--quiet",
        ],
        "diff --cached",
        notes,
    ) else {
        return false;
    };
    if staged_changed
        && !run_bl_cmd(
            &bin,
            repo,
            cfg.as_deref(),
            &["git", "--staged", "--pre-commit"],
            &[OsStr::new(".")],
            "git-staged",
            notes,
        )
    {
        return false;
    }

    let Ok(unstaged_changed) = git_diff_has_changes(
        repo,
        &["diff", "--no-ext-diff", "--no-textconv", "--quiet"],
        "diff",
        notes,
    ) else {
        return false;
    };
    if unstaged_changed
        && !run_bl_cmd(
            &bin,
            repo,
            cfg.as_deref(),
            &["git", "--pre-commit"],
            &[OsStr::new(".")],
            "git-unstaged",
            notes,
        )
    {
        return false;
    }

    let Some(untracked) = collect_untracked_files(repo, notes) else {
        return false;
    };
    for chunk in untracked.chunks(64) {
        let targets: Vec<&OsStr> = chunk.iter().map(|p| p.as_os_str()).collect();
        if !run_bl_cmd(
            &bin,
            repo,
            cfg.as_deref(),
            &["dir"],
            &targets,
            "git-untracked",
            notes,
        ) {
            return false;
        }
    }

    true
}

fn build_forbidden_patterns() -> Vec<(String, String)> {
    let mut patterns: Vec<(String, String)> = Vec::new();

    let mut users: Vec<String> = Vec::new();
    for var in ["USER", "LOGNAME", "USERNAME"] {
        if let Ok(val) = env::var(var) {
            let trimmed = val.trim();
            if !trimmed.is_empty() && !users.iter().any(|u| u == trimmed) {
                users.push(trimmed.to_string());
            }
        }
    }
    if let Some(home) = home_dir() {
        if let Some(name) = home.file_name().and_then(|s| s.to_str()) {
            if !name.is_empty() && !users.iter().any(|u| u == name) {
                users.push(name.to_string());
            }
        }
    }

    for u in users {
        patterns.push((format!("/home/{u}"), "home_user_path".to_string()));
        patterns.push((format!("/Users/{u}"), "home_user_path".to_string()));
    }

    let model_dash = ["SM", "-", "S948", "Q"].concat();
    let model_under = ["SM", "_", "S948", "Q"].concat();
    patterns.push((model_dash, "device_model".to_string()));
    patterns.push((model_under, "device_model".to_string()));

    if let Ok(extra) = env::var("POLICY_GUARD_DEVICE_MODELS") {
        for raw in extra.split(',') {
            let pat = raw.trim();
            if !pat.is_empty() {
                patterns.push((pat.to_string(), "device_model".to_string()));
            }
        }
    }

    patterns
}

fn is_test_path(rel_path: &str) -> bool {
    let lower = rel_path.to_ascii_lowercase();
    for component in lower.split(['/', '\\']) {
        if component == "test"
            || component == "tests"
            || component == "__tests__"
            || component == "spec"
            || component == "specs"
        {
            return true;
        }
    }
    let file_name = lower.rsplit(['/', '\\']).next().unwrap_or(&lower);
    let stem = file_name.split('.').next().unwrap_or(file_name);
    stem == "test"
        || stem == "tests"
        || file_name.starts_with("test_")
        || file_name.starts_with("tests_")
        || file_name.contains("_test.")
        || file_name.contains("_tests.")
        || file_name.contains(".test.")
        || file_name.contains(".tests.")
        || file_name.contains(".spec.")
        || file_name.contains("_spec.")
}

/// Canonical harness tokens aligned with the shared `pr-harness-guard.yml` allowlist.
/// Aliases and unknown names are rejected fail-closed rather than normalized.
const CANONICAL_HARNESSES: [&str; 7] =
    ["dsh", "agy", "opencode", "gemini", "human", "claude", "bot"];

fn canonical_harness_name(name: &str) -> Option<&'static str> {
    let normalized = name.trim().to_ascii_lowercase();
    CANONICAL_HARNESSES
        .iter()
        .copied()
        .find(|candidate| normalized == *candidate)
}

const FORBIDDEN_HARNESS_ALIAS_KEYS: &[&str] = &[
    "codex",
    "antigravity",
    "antigravitycli",
    "claudecode",
    "deepseek",
    "deepseekharness",
    "geminitask",
    "opencode",
    "dsh",
    "agy",
    "gemini",
    "human",
    "claude",
    "bot",
];

fn normalize_harness_key(token: &str) -> String {
    token
        .trim()
        .to_ascii_lowercase()
        .chars()
        .filter(|&c| c != '-' && c != '_')
        .collect()
}

fn is_forbidden_harness_alias(token: &str) -> bool {
    if canonical_harness_name(token).is_some() {
        return false;
    }
    let key = normalize_harness_key(token);
    FORBIDDEN_HARNESS_ALIAS_KEYS.contains(&key.as_str())
}

fn is_valid_harness_token(token: &str) -> bool {
    let bytes = token.as_bytes();
    let Some(&first) = bytes.first() else {
        return false;
    };
    first.is_ascii_alphanumeric()
        && bytes
            .iter()
            .all(|b| b.is_ascii_alphanumeric() || *b == b'_' || *b == b'-')
}

fn parse_extra_allowed_harnesses(raw: &str) -> Result<Vec<String>, String> {
    let trimmed = raw.trim();
    if trimmed.is_empty() {
        return Ok(Vec::new());
    }
    let mut out = Vec::new();
    for part in trimmed.split(',') {
        let token = part.trim();
        if !is_valid_harness_token(token) {
            return Err(format!(
                "invalid --extra-allowed-harnesses token '{token}'; expected ASCII alphanumeric, '_', or '-'"
            ));
        }
        if is_forbidden_harness_alias(token) {
            return Err(format!(
                "forbidden alias in --extra-allowed-harnesses: '{token}' (use canonical harness token)"
            ));
        }
        let normalized = token.to_ascii_lowercase();
        if !out.contains(&normalized) {
            out.push(normalized);
        }
    }
    Ok(out)
}

fn parse_harness_with_extras(name: &str, extras: &[String]) -> Result<String, String> {
    if let Some(canonical) = canonical_harness_name(name) {
        return Ok(canonical.to_string());
    }
    let normalized = name.trim().to_ascii_lowercase();
    if !is_forbidden_harness_alias(&normalized)
        && extras.iter().any(|candidate| candidate == &normalized)
    {
        return Ok(normalized);
    }
    let mut allowed: Vec<&str> = CANONICAL_HARNESSES.to_vec();
    for extra in extras {
        if !allowed.contains(&extra.as_str()) {
            allowed.push(extra.as_str());
        }
    }
    Err(format!(
        "unknown or non-canonical harness '{name}'; expected one of: {}",
        allowed.join("|")
    ))
}

#[cfg(test)]
fn parse_canonical_harness(name: &str) -> Result<String, String> {
    parse_harness_with_extras(name, &[])
}

fn effective_contributors(cfg: &CliConfig) -> Vec<String> {
    let mut contributors = Vec::new();
    if let Some(author) = cfg.pr_author_harness.as_deref() {
        contributors.push(author.to_string());
    }
    for contributor in &cfg.contributor_harnesses {
        if !contributors.iter().any(|existing| existing == contributor) {
            contributors.push(contributor.clone());
        }
    }
    contributors
}

fn run_git(repo: &Path, args: &[&str]) -> Result<std::process::Output, String> {
    Command::new("git")
        // INVARIANT: repository-local config must not start helper processes.
        .arg("-c")
        .arg("core.fsmonitor=false")
        .arg("-C")
        .arg(repo)
        .args(args)
        .output()
        .map_err(|e| format!("failed to run git {}: {e}", args.join(" ")))
}

/// Extract only added lines (`+` excluding `+++` headers) from unified git diff output,
/// so removing a forbidden pattern or touching nearby context does not trigger false positives.
fn extract_added_diff_lines(diff_text: &str) -> String {
    let mut out = String::new();
    for line in diff_text.lines() {
        if let Some(added) = line.strip_prefix('+') {
            if !line.starts_with("+++") {
                out.push_str(added);
                out.push('\n');
            }
        }
    }
    out
}

/// Verify that no component of `rel` under `repo` is a symlink or parent traversal,
/// then read at most `max_bytes` from the regular file without unbounded allocation.
fn read_regular_untracked_file(repo: &Path, rel: &Path, max_bytes: u64) -> Option<Vec<u8>> {
    use std::path::Component;

    let mut cursor = repo.to_path_buf();
    let mut saw_normal = false;
    for comp in rel.components() {
        match comp {
            Component::Normal(part) => {
                saw_normal = true;
                cursor.push(part);
                let meta = fs::symlink_metadata(&cursor).ok()?;
                if meta.file_type().is_symlink() {
                    return None;
                }
            }
            Component::CurDir => {}
            Component::ParentDir | Component::RootDir | Component::Prefix(_) => return None,
        }
    }
    if !saw_normal {
        return None;
    }

    let leaf_meta = fs::symlink_metadata(&cursor).ok()?;
    if !leaf_meta.is_file() || leaf_meta.len() > max_bytes {
        return None;
    }

    let file = File::open(&cursor).ok()?;
    let opened_meta = file.metadata().ok()?;
    if !opened_meta.is_file() || opened_meta.len() > max_bytes {
        return None;
    }

    let mut buf = Vec::with_capacity(opened_meta.len().min(65_536) as usize);
    file.take(max_bytes.saturating_add(1))
        .read_to_end(&mut buf)
        .ok()?;
    if (buf.len() as u64) > max_bytes {
        return None;
    }
    Some(buf)
}

fn scan_git_repo(repo: &Path, notes: &mut Vec<String>) -> (bool, bool) {
    let inside = match run_git(repo, &["rev-parse", "--is-inside-work-tree"]) {
        Ok(out) => out.status.success() && String::from_utf8_lossy(&out.stdout).trim() == "true",
        Err(err) => {
            notes.push(err);
            return (false, false);
        }
    };

    if !inside {
        notes.push(format!("{} is not a git work tree", repo.display()));
        return (false, false);
    }

    let has_head = match run_git(repo, &["rev-parse", "--verify", "HEAD"]) {
        Ok(out) => out.status.success(),
        Err(_) => false,
    };

    let mut changed_files: Vec<String> = Vec::new();
    let diff_name_args: &[&str] = if has_head {
        &["diff", "--name-only", "-z", "HEAD"]
    } else {
        &["diff", "--cached", "--name-only", "-z"]
    };
    match run_git(repo, diff_name_args) {
        Ok(out) if out.status.success() => {
            for raw in out.stdout.split(|&b| b == 0) {
                if !raw.is_empty() {
                    changed_files.push(String::from_utf8_lossy(raw).into_owned());
                }
            }
        }
        Ok(out) => {
            notes.push(format!(
                "git diff --name-only failed: {}",
                String::from_utf8_lossy(&out.stderr).trim()
            ));
            return (false, false);
        }
        Err(err) => {
            notes.push(err);
            return (false, false);
        }
    }

    let mut untracked_raw: Vec<Vec<u8>> = Vec::new();
    match run_git(repo, &["ls-files", "--others", "--exclude-standard", "-z"]) {
        Ok(out) if out.status.success() => {
            for raw in out.stdout.split(|&b| b == 0) {
                if !raw.is_empty() {
                    untracked_raw.push(raw.to_vec());
                    let path = String::from_utf8_lossy(raw).into_owned();
                    if !changed_files.iter().any(|f| f == &path) {
                        changed_files.push(path);
                    }
                }
            }
        }
        Ok(out) => {
            notes.push(format!(
                "git ls-files failed: {}",
                String::from_utf8_lossy(&out.stderr).trim()
            ));
            return (false, false);
        }
        Err(err) => {
            notes.push(err);
            return (false, false);
        }
    }

    let test_files_changed = changed_files.iter().any(|p| is_test_path(p));

    let mut scan_corpus = String::new();
    let diff_args: &[&str] = if has_head {
        &[
            "diff",
            "--no-ext-diff",
            "--no-textconv",
            "--no-color",
            "HEAD",
        ]
    } else {
        &[
            "diff",
            "--no-ext-diff",
            "--no-textconv",
            "--no-color",
            "--cached",
        ]
    };
    match run_git(repo, diff_args) {
        Ok(out) if out.status.success() => {
            scan_corpus.push_str(&extract_added_diff_lines(&String::from_utf8_lossy(
                &out.stdout,
            )));
        }
        Ok(out) => {
            notes.push(format!(
                "git diff failed: {}",
                String::from_utf8_lossy(&out.stderr).trim()
            ));
            return (false, test_files_changed);
        }
        Err(err) => {
            notes.push(err);
            return (false, test_files_changed);
        }
    }

    if !has_head {
        match run_git(
            repo,
            &["diff", "--no-ext-diff", "--no-textconv", "--no-color"],
        ) {
            Ok(out) if out.status.success() => {
                let added = extract_added_diff_lines(&String::from_utf8_lossy(&out.stdout));
                if !added.is_empty() {
                    scan_corpus.push('\n');
                    scan_corpus.push_str(&added);
                }
            }
            Ok(out) => {
                notes.push(format!(
                    "git diff failed: {}",
                    String::from_utf8_lossy(&out.stderr).trim()
                ));
                return (false, test_files_changed);
            }
            Err(err) => {
                notes.push(err);
                return (false, test_files_changed);
            }
        }
    }

    let mut untracked_skipped = false;
    let mut total_untracked_bytes: u64 = 0;
    for raw in &untracked_raw {
        let Some(rel) = path_from_git_bytes(raw) else {
            untracked_skipped = true;
            continue;
        };
        let remaining_budget = MAX_TOTAL_UNTRACKED_BYTES.saturating_sub(total_untracked_bytes);
        let file_limit = MAX_UNTRACKED_FILE_BYTES.min(remaining_budget);
        match read_regular_untracked_file(repo, &rel, file_limit) {
            Some(bytes) if !bytes.contains(&0) => {
                total_untracked_bytes = total_untracked_bytes.saturating_add(bytes.len() as u64);
                scan_corpus.push('\n');
                scan_corpus.push_str(&String::from_utf8_lossy(&bytes));
            }
            _ => {
                untracked_skipped = true;
            }
        }
    }

    let patterns = build_forbidden_patterns();
    let mut clean = !untracked_skipped;
    if untracked_skipped {
        notes.push(
            "some untracked files could not be scanned (too large, binary, symlink, or unreadable); failing closed"
                .to_string(),
        );
    }
    for (pat, kind) in &patterns {
        if scan_corpus.contains(pat.as_str()) {
            notes.push(format!(
                "sanitization hit ({kind}) in git diff/untracked files"
            ));
            clean = false;
        }
    }

    (clean, test_files_changed)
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
            c if (c as u32) < 0x20 => {
                out.push_str(&format!("\\u{:04x}", c as u32));
            }
            c => out.push(c),
        }
    }
    out
}

fn extract_json_string(json: &str, key: &str) -> Option<String> {
    let needle = format!("\"{key}\":");
    let idx = json.find(&needle)? + needle.len();
    let rest = json[idx..].trim_start();
    let rest = rest.strip_prefix('"')?;
    let mut out = String::new();
    let mut chars = rest.chars();
    while let Some(c) = chars.next() {
        match c {
            '"' => return Some(out),
            '\\' => {
                let esc = chars.next()?;
                match esc {
                    '"' => out.push('"'),
                    '\\' => out.push('\\'),
                    'n' => out.push('\n'),
                    'r' => out.push('\r'),
                    't' => out.push('\t'),
                    other => out.push(other),
                }
            }
            other => out.push(other),
        }
    }
    None
}

fn is_json_delimiter(c: Option<char>) -> bool {
    matches!(c, None | Some(',' | '}' | ']' | ' ' | '\t' | '\n' | '\r'))
}

fn extract_json_bool(json: &str, key: &str) -> Option<bool> {
    let needle = format!("\"{key}\":");
    let idx = json.find(&needle)? + needle.len();
    let rest = json[idx..].trim_start();
    if rest
        .strip_prefix("true")
        .is_some_and(|after| is_json_delimiter(after.chars().next()))
    {
        Some(true)
    } else if rest
        .strip_prefix("false")
        .is_some_and(|after| is_json_delimiter(after.chars().next()))
    {
        Some(false)
    } else {
        None
    }
}

fn extract_json_string_array(json: &str, key: &str) -> Option<Vec<String>> {
    let needle = format!("\"{key}\":");
    let idx = json.find(&needle)? + needle.len();
    let rest = json[idx..].trim_start();
    let mut chars = rest.strip_prefix('[')?.chars().peekable();
    let mut items = Vec::new();
    loop {
        while chars.peek().is_some_and(|c| c.is_ascii_whitespace()) {
            chars.next();
        }
        match chars.peek().copied() {
            Some(']') if items.is_empty() => {
                chars.next();
                return Some(items);
            }
            Some('"') => {
                chars.next();
                let mut item = String::new();
                let mut closed = false;
                while let Some(c) = chars.next() {
                    match c {
                        '"' => {
                            closed = true;
                            break;
                        }
                        '\\' => {
                            let esc = chars.next()?;
                            match esc {
                                '"' => item.push('"'),
                                '\\' => item.push('\\'),
                                'n' => item.push('\n'),
                                'r' => item.push('\r'),
                                't' => item.push('\t'),
                                other => item.push(other),
                            }
                        }
                        other => item.push(other),
                    }
                }
                if !closed {
                    return None;
                }
                items.push(item);
                while chars.peek().is_some_and(|c| c.is_ascii_whitespace()) {
                    chars.next();
                }
                match chars.next() {
                    Some(',') => continue,
                    Some(']') => return Some(items),
                    _ => return None,
                }
            }
            _ => return None,
        }
    }
}

fn parse_lean_verdict(
    exit_code: i32,
    lean_stdout: &str,
    notes: &mut Vec<String>,
) -> Result<(bool, String, Vec<String>), String> {
    let is_allowed = extract_json_bool(lean_stdout, "allowed")
        .ok_or_else(|| format!("unexpected JSON from policy-guard-lean: {lean_stdout}"))?;
    let decision = match extract_json_string(lean_stdout, "decision") {
        Some(d) if matches!(d.as_str(), "allow" | "force_ask" | "deny") => d,
        Some(_) => {
            return Err(format!(
                "unexpected decision from policy-guard-lean: {lean_stdout}"
            ));
        }
        None => {
            notes.push(
                "policy-guard-lean omitted decision field; rebuild with `lake build`".to_string(),
            );
            if is_allowed {
                "allow".to_string()
            } else {
                "force_ask".to_string()
            }
        }
    };
    if (decision == "allow") != is_allowed {
        return Err(format!(
            "inconsistent decision/allowed from policy-guard-lean: {lean_stdout}"
        ));
    }
    if (exit_code == 0) != is_allowed {
        return Err(format!(
            "inconsistent exit code ({exit_code}) and allowed ({is_allowed}) from policy-guard-lean"
        ));
    }
    let missing_facts = extract_json_string_array(lean_stdout, "missing_facts")
        .ok_or_else(|| format!("unexpected missing_facts from policy-guard-lean: {lean_stdout}"))?;
    if is_allowed != missing_facts.is_empty() {
        return Err(format!(
            "inconsistent allowed ({is_allowed}) and missing_facts from policy-guard-lean"
        ));
    }
    Ok((is_allowed, decision, missing_facts))
}

fn run() -> Result<i32, String> {
    let start = Instant::now();
    let cfg = parse_args(env::args().skip(1))?;
    if cfg.help {
        print_usage();
        return Ok(0);
    }

    let action = cfg
        .action
        .as_deref()
        .ok_or_else(|| "--action <name> is required (use --help for usage)".to_string())?;
    let lean_bin = resolve_lean_bin(cfg.lean_bin.as_ref())?;

    let mut facts = CollectedFacts {
        repo_is_public: cfg.repo_is_public,
        betterleaks_passed: cfg.betterleaks_passed_flag,
        sanitized_passed: cfg.sanitized_passed_flag,
        author_anonymous: cfg.author_anonymous,
        tests_passed: cfg.tests_passed,
        test_files_changed: cfg.test_files_changed_flag,
        expectations_intact: cfg.expectations_intact,
        human_approved: cfg.human_approved,
        recoverable: cfg.recoverable,
        executor_harness: cfg.executor_harness.clone(),
        contributor_harnesses: effective_contributors(&cfg),
        review_covers_head: cfg.review_covers_head,
        creator_preflight_project: cfg.creator_preflight_project,
        masters_path_target: cfg.masters_path_target,
        notes: Vec::new(),
    };

    if let Some(repo) = cfg.repo.as_ref() {
        if !repo.is_dir() {
            return Err(format!(
                "--repo path is not a directory: {}",
                repo.display()
            ));
        }
        if !cfg.betterleaks_passed_flag {
            facts.betterleaks_passed = run_betterleaks(repo, &mut facts.notes);
        }
        let (git_sanitized, git_test_changed) = scan_git_repo(repo, &mut facts.notes);
        if !cfg.sanitized_passed_flag {
            facts.sanitized_passed = git_sanitized;
        }
        if git_test_changed {
            facts.test_files_changed = true;
        }
    }

    let mut cmd = Command::new(&lean_bin);
    cmd.arg("--action").arg(action);
    if facts.repo_is_public {
        cmd.arg("--public");
    }
    if facts.betterleaks_passed {
        cmd.arg("--betterleaks-passed");
    }
    if facts.sanitized_passed {
        cmd.arg("--sanitized-passed");
    }
    if facts.author_anonymous {
        cmd.arg("--author-anonymous");
    }
    if facts.tests_passed {
        cmd.arg("--tests-passed");
    }
    if facts.test_files_changed {
        cmd.arg("--test-files-changed");
    }
    if facts.expectations_intact {
        cmd.arg("--expectations-intact");
    }
    if facts.human_approved {
        cmd.arg("--human-approved");
    }
    if !cfg.extra_allowed_harnesses.is_empty() {
        cmd.arg("--extra-allowed-harnesses")
            .arg(cfg.extra_allowed_harnesses.join(","));
    }
    if let Some(executor) = facts.executor_harness.as_deref() {
        cmd.arg("--executor-harness").arg(executor);
    }
    for contributor in &facts.contributor_harnesses {
        cmd.arg("--contributor-harness").arg(contributor);
    }
    if facts.review_covers_head {
        cmd.arg("--review-covers-head");
    }
    if facts.recoverable {
        cmd.arg("--recoverable");
    }
    if facts.creator_preflight_project {
        cmd.arg("--creator-preflight-project");
    }
    if facts.masters_path_target {
        cmd.arg("--masters-path-target");
    }

    let lean_start = Instant::now();
    let output = cmd
        .output()
        .map_err(|e| format!("failed to invoke {}: {e}", lean_bin.display()))?;
    let lean_latency_ms = lean_start.elapsed().as_secs_f64() * 1000.0;

    let code = output.status.code().unwrap_or(2);
    if code != 0 && code != 1 {
        let stderr = String::from_utf8_lossy(&output.stderr);
        return Err(format!(
            "policy-guard-lean exited with code {code}: {}",
            stderr.trim()
        ));
    }

    let lean_stdout = String::from_utf8_lossy(&output.stdout).trim().to_string();
    let (is_allowed, decision, missing_facts) =
        parse_lean_verdict(code, &lean_stdout, &mut facts.notes)?;

    let total_latency_ms = start.elapsed().as_secs_f64() * 1000.0;
    let missing_json = missing_facts
        .iter()
        .map(|s| format!("\"{}\"", escape_json(s)))
        .collect::<Vec<_>>()
        .join(",");
    let notes_json = facts
        .notes
        .iter()
        .map(|s| format!("\"{}\"", escape_json(s)))
        .collect::<Vec<_>>()
        .join(",");
    let executor_json = facts
        .executor_harness
        .as_deref()
        .map(|h| format!("\"{}\"", escape_json(h)))
        .unwrap_or_else(|| "null".to_string());
    let contributors_json = facts
        .contributor_harnesses
        .iter()
        .map(|h| format!("\"{}\"", escape_json(h)))
        .collect::<Vec<_>>()
        .join(",");

    println!(
        "{{\"decision\":\"{}\",\"allowed\":{},\"missing_facts\":[{}],\"action\":\"{}\",\"latency_ms\":{:.3},\"lean_latency_ms\":{:.3},\"facts\":{{\"repo_is_public\":{},\"betterleaks_passed\":{},\"sanitized_passed\":{},\"author_anonymous\":{},\"tests_passed\":{},\"test_files_changed\":{},\"expectations_intact\":{},\"human_approved\":{},\"recoverable\":{},\"executor_harness\":{},\"contributor_harnesses\":[{}],\"review_covers_head\":{},\"creator_preflight_project\":{},\"masters_path_target\":{}}},\"notes\":[{}]}}",
        escape_json(&decision),
        is_allowed,
        missing_json,
        escape_json(action),
        total_latency_ms,
        lean_latency_ms,
        facts.repo_is_public,
        facts.betterleaks_passed,
        facts.sanitized_passed,
        facts.author_anonymous,
        facts.tests_passed,
        facts.test_files_changed,
        facts.expectations_intact,
        facts.human_approved,
        facts.recoverable,
        executor_json,
        contributors_json,
        facts.review_covers_head,
        facts.creator_preflight_project,
        facts.masters_path_target,
        notes_json
    );

    record_audit_event(
        &decision,
        is_allowed,
        action,
        &missing_facts,
        total_latency_ms,
        lean_latency_ms,
        cfg.repo.as_deref(),
    );

    Ok(if is_allowed { 0 } else { 1 })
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

fn sanitize_repo_label(repo: &Path) -> Option<String> {
    let resolved = fs::canonicalize(repo).unwrap_or_else(|_| repo.to_path_buf());
    let name = resolved.file_name()?.to_str()?.trim();
    if name.is_empty() {
        None
    } else {
        Some(name.to_string())
    }
}

fn is_valid_git_sha(raw: &str) -> bool {
    let len = raw.len();
    (len == 40 || len == 64) && raw.bytes().all(|b| b.is_ascii_hexdigit())
}

fn run_git_stdout_with_timeout(
    repo: &Path,
    args: &[&str],
    timeout: std::time::Duration,
) -> Option<String> {
    use std::io::Read;
    use std::process::Stdio;
    let mut child = Command::new("git")
        // INVARIANT: repository-local config must not start helper processes.
        .arg("-c")
        .arg("core.fsmonitor=false")
        .arg("-C")
        .arg(repo)
        .args(args)
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::null())
        .spawn()
        .ok()?;
    let deadline = Instant::now() + timeout;
    loop {
        match child.try_wait() {
            Ok(Some(status)) => {
                if !status.success() {
                    return None;
                }
                let mut buf = String::new();
                child.stdout?.read_to_string(&mut buf).ok()?;
                return Some(buf.trim().to_string());
            }
            Ok(None) => {
                if Instant::now() >= deadline {
                    let _ = child.kill();
                    let _ = child.wait();
                    return None;
                }
                std::thread::sleep(std::time::Duration::from_millis(10));
            }
            Err(_) => {
                let _ = child.kill();
                let _ = child.wait();
                return None;
            }
        }
    }
}

fn resolve_audit_repo_context(repo: Option<&Path>) -> (Option<String>, Option<String>) {
    let Some(repo_path) = repo else {
        return (None, None);
    };
    let timeout = std::time::Duration::from_secs(2);
    let root = run_git_stdout_with_timeout(repo_path, &["rev-parse", "--show-toplevel"], timeout)
        .map(PathBuf::from);
    let target = root.as_deref().unwrap_or(repo_path);
    let repo_label = sanitize_repo_label(target);
    let head_sha = if root.is_some() {
        run_git_stdout_with_timeout(target, &["rev-parse", "HEAD"], timeout)
            .filter(|s| is_valid_git_sha(s))
    } else {
        None
    };
    (repo_label, head_sha)
}

#[cfg(test)]
fn format_audit_jsonl(
    ts_unix: u64,
    decision: &str,
    allowed: bool,
    action: &str,
    missing_facts: &[String],
    latency_ms: f64,
    lean_latency_ms: f64,
) -> String {
    format_audit_jsonl_with_context(
        ts_unix,
        decision,
        allowed,
        action,
        missing_facts,
        latency_ms,
        lean_latency_ms,
        None,
        None,
    )
}

#[allow(clippy::too_many_arguments)]
fn format_audit_jsonl_with_context(
    ts_unix: u64,
    decision: &str,
    allowed: bool,
    action: &str,
    missing_facts: &[String],
    latency_ms: f64,
    lean_latency_ms: f64,
    repo_label: Option<&str>,
    head_sha: Option<&str>,
) -> String {
    let missing_json = missing_facts
        .iter()
        .map(|s| format!("\"{}\"", escape_json(s)))
        .collect::<Vec<_>>()
        .join(",");
    let mut out = format!(
        "{{\"ts_unix\":{ts_unix},\"source\":\"policy-guard\",\"decision\":\"{}\",\"allowed\":{allowed},\"action\":\"{}\",\"missing_facts\":[{missing_json}],\"latency_ms\":{latency_ms:.3},\"lean_latency_ms\":{lean_latency_ms:.3}",
        escape_json(decision),
        escape_json(action),
    );
    if let Some(repo) = repo_label.map(str::trim).filter(|s| !s.is_empty()) {
        out.push_str(&format!(",\"repo\":\"{}\"", escape_json(repo)));
    }
    if let Some(sha) = head_sha.map(str::trim).filter(|s| is_valid_git_sha(s)) {
        out.push_str(&format!(",\"head_sha\":\"{}\"", escape_json(sha)));
    }
    out.push('}');
    out
}

fn append_audit_line(path: &Path, line: &str) {
    if let Some(parent) = path.parent() {
        if !parent.as_os_str().is_empty() {
            let _ = fs::create_dir_all(parent);
        }
    }
    match fs::symlink_metadata(path) {
        Ok(meta) if !meta.file_type().is_file() => return,
        Ok(_) => {}
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
        Err(_) => return,
    }
    let mut opts = OpenOptions::new();
    opts.create(true).append(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;
        opts.mode(0o600);
    }
    let opened = opts.open(path);
    if let Ok(mut file) = opened {
        if !file.metadata().is_ok_and(|m| m.file_type().is_file()) {
            return;
        }
        let mut buf = String::with_capacity(line.len() + 1);
        buf.push_str(line);
        buf.push('\n');
        let _ = file.write_all(buf.as_bytes());
    }
}

fn record_audit_event(
    decision: &str,
    allowed: bool,
    action: &str,
    missing_facts: &[String],
    latency_ms: f64,
    lean_latency_ms: f64,
    repo: Option<&Path>,
) {
    let explicit = env::var("POLICY_GUARD_AUDIT_LOG").ok();
    let xdg = env::var("XDG_STATE_HOME").ok();
    let home = home_dir().and_then(|p| p.into_os_string().into_string().ok());
    let Some(path) =
        resolve_audit_log_path_from(explicit.as_deref(), xdg.as_deref(), home.as_deref())
    else {
        return;
    };
    let (repo_label, head_sha) = resolve_audit_repo_context(repo);
    let ts_unix = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_secs())
        .unwrap_or(0);
    let line = format_audit_jsonl_with_context(
        ts_unix,
        decision,
        allowed,
        action,
        missing_facts,
        latency_ms,
        lean_latency_ms,
        repo_label.as_deref(),
        head_sha.as_deref(),
    );
    append_audit_line(&path, &line);
}

fn main() -> ExitCode {
    match run() {
        Ok(0) => ExitCode::SUCCESS,
        Ok(1) => ExitCode::from(1),
        Ok(code) => ExitCode::from(code as u8),
        Err(err) => {
            eprintln!("policy-guard error: {err}");
            ExitCode::from(2)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::time::{SystemTime, UNIX_EPOCH};

    fn make_temp_dir(label: &str) -> PathBuf {
        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map(|d| d.as_nanos())
            .unwrap_or(0);
        let dir = env::temp_dir().join(format!("pg-unit-{label}-{}-{nanos}", std::process::id()));
        fs::create_dir_all(&dir).unwrap();
        dir
    }

    #[test]
    fn resolves_betterleaks_config_priority() {
        let dir = make_temp_dir("cfg");
        assert_eq!(resolve_betterleaks_config(&dir), Ok(None));

        let gitleaks = dir.join(".gitleaks.toml");
        fs::write(&gitleaks, "title = \"g\"\n").unwrap();
        assert_eq!(resolve_betterleaks_config(&dir), Ok(Some(gitleaks)));

        let betterleaks = dir.join(".betterleaks.toml");
        fs::write(&betterleaks, "title = \"b\"\n").unwrap();
        assert_eq!(resolve_betterleaks_config(&dir), Ok(Some(betterleaks)));

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn parses_cli_args_and_errors() {
        let cfg = parse_args(
            ["--action", "commitPush", "--public", "--author-anonymous"].map(String::from),
        )
        .unwrap();
        assert_eq!(cfg.action.as_deref(), Some("commitPush"));
        assert!(cfg.repo_is_public);
        assert!(cfg.author_anonymous);

        let help_cfg = parse_args(["--help"].map(String::from)).unwrap();
        assert!(help_cfg.help);

        assert!(parse_args(["--unknown"].map(String::from)).is_err());
        assert!(parse_args(["--action"].map(String::from)).is_err());
    }

    #[test]
    fn parses_creator_master_write_scope_flags() {
        let cfg = parse_args(
            [
                "--action",
                "creatorMasterWrite",
                "--creator-preflight-project",
                "--masters-path-target",
            ]
            .map(String::from),
        )
        .unwrap();
        assert_eq!(cfg.action.as_deref(), Some("creatorMasterWrite"));
        assert!(cfg.creator_preflight_project);
        assert!(cfg.masters_path_target);

        let default_cfg = parse_args(["--action", "creatorMasterWrite"].map(String::from)).unwrap();
        assert!(!default_cfg.creator_preflight_project);
        assert!(!default_cfg.masters_path_target);
    }

    #[test]
    fn detects_test_paths_accurately() {
        assert!(is_test_path("tests/integration.rs"));
        assert!(is_test_path("src/foo_test.rs"));
        assert!(is_test_path("pkg/spec/handler.spec.ts"));
        assert!(is_test_path("src/test.rs"));
        assert!(is_test_path("src/tests.rs"));
        assert!(is_test_path("test.rs"));
        assert!(!is_test_path("src/main.rs"));
        assert!(!is_test_path("docs/testing-guide.md"));
        assert!(!is_test_path("src/testing.rs"));
        assert!(!is_test_path("src/latest.rs"));
    }

    #[test]
    fn parses_pr_approve_or_merge_args() {
        let cfg = parse_args(
            [
                "--action",
                "prApproveOrMerge",
                "--executor-harness",
                " DSH ",
                "--pr-author-harness",
                "gemini",
                "--contributor-harness",
                "opencode",
                "--contributor-harness",
                "agy",
                "--review-covers-head",
                "--tests-passed",
            ]
            .map(String::from),
        )
        .unwrap();
        assert_eq!(cfg.action.as_deref(), Some("prApproveOrMerge"));
        assert_eq!(cfg.executor_harness.as_deref(), Some("dsh"));
        assert_eq!(cfg.pr_author_harness.as_deref(), Some("gemini"));
        assert_eq!(
            cfg.contributor_harnesses,
            vec!["opencode".to_string(), "agy".to_string()]
        );
        assert_eq!(
            effective_contributors(&cfg),
            vec![
                "gemini".to_string(),
                "opencode".to_string(),
                "agy".to_string()
            ]
        );
        assert!(cfg.review_covers_head);
        assert!(cfg.tests_passed);

        assert!(parse_args(["--executor-harness"].map(String::from)).is_err());
        assert!(parse_args(["--pr-author-harness"].map(String::from)).is_err());
        assert!(parse_args(["--contributor-harness"].map(String::from)).is_err());
        let removed =
            parse_args(["--action", "prApproveOrMerge", "--different-harness"].map(String::from))
                .unwrap_err();
        assert!(removed.contains("removed"));
    }

    #[test]
    fn harness_parser_accepts_only_canonical_tokens() {
        assert_eq!(canonical_harness_name(" dsh "), Some("dsh"));
        assert_eq!(canonical_harness_name("DSH"), Some("dsh"));
        for token in ["agy", "opencode", "gemini", "human", "claude", "bot"] {
            assert_eq!(canonical_harness_name(token), Some(token));
        }
        for alias in [
            "antigravity",
            "antigravity-cli",
            "deepseek-harness",
            "open-code",
            "gemini-task",
            "claude-code",
            "",
            "   ",
            "unknown",
        ] {
            assert_eq!(canonical_harness_name(alias), None, "alias={alias}");
            assert!(parse_canonical_harness(alias).is_err(), "alias={alias}");
        }

        let cfg = CliConfig {
            pr_author_harness: Some("gemini".to_string()),
            contributor_harnesses: vec!["dsh".to_string(), "gemini".to_string(), "bot".to_string()],
            ..CliConfig::default()
        };
        assert_eq!(
            effective_contributors(&cfg),
            vec!["gemini".to_string(), "dsh".to_string(), "bot".to_string()]
        );
    }

    #[test]
    fn extra_allowed_harnesses_work_regardless_of_flag_order_and_fail_closed() {
        assert!(
            parse_args(
                [
                    "--action",
                    "prApproveOrMerge",
                    "--pr-author-harness",
                    "copilot"
                ]
                .map(String::from)
            )
            .is_err()
        );

        let cfg = parse_args(
            [
                "--action",
                "prApproveOrMerge",
                "--pr-author-harness",
                "copilot",
                "--executor-harness",
                "dsh",
                "--extra-allowed-harnesses",
                "copilot, Custom_Agent",
            ]
            .map(String::from),
        )
        .unwrap();
        assert_eq!(cfg.pr_author_harness.as_deref(), Some("copilot"));
        assert_eq!(cfg.executor_harness.as_deref(), Some("dsh"));
        assert_eq!(
            cfg.extra_allowed_harnesses,
            vec!["copilot".to_string(), "custom_agent".to_string()]
        );

        assert!(parse_extra_allowed_harnesses("bad token").is_err());
        assert!(parse_extra_allowed_harnesses("copilot,").is_err());
        assert!(parse_extra_allowed_harnesses("copilot;rm").is_err());
        assert!(parse_extra_allowed_harnesses("-copilot").is_err());
        assert!(parse_extra_allowed_harnesses("_copilot").is_err());
        for alias in [
            "antigravity",
            "claude-code",
            "gemini-task",
            "codex",
            "deepseek",
            "deepseek-harness",
            "antigravity-cli",
            "open-code",
            "open_code",
            "claude_code",
            "gemini_task",
            "deepseek_harness",
            "d-s-h",
        ] {
            assert!(
                parse_extra_allowed_harnesses(alias).is_err(),
                "forbidden alias must be rejected: {alias}"
            );
        }
        assert!(
            parse_args(
                [
                    "--action",
                    "readOnly",
                    "--extra-allowed-harnesses",
                    "--public"
                ]
                .map(String::from)
            )
            .is_err()
        );
        assert!(
            parse_args(
                [
                    "--action",
                    "readOnly",
                    "--extra-allowed-harnesses",
                    "copilot",
                    "--extra-allowed-harnesses",
                    "custom",
                ]
                .map(String::from)
            )
            .is_err()
        );
    }

    #[test]
    fn extracts_only_added_lines_from_git_diff() {
        let leaked = ["/", "home", "/example/secret.txt"].concat();
        let diff = format!(
            "--- a/config.txt\n+++ b/config.txt\n@@ -1,2 +1,2 @@\n {leaked}\n-{leaked}\n+sanitized_path\n"
        );
        let added = extract_added_diff_lines(&diff);
        assert_eq!(added, "sanitized_path\n");
        assert!(!added.contains(&leaked));

        let diff_adding = format!("--- a/a.txt\n+++ b/a.txt\n@@ -1 +1 @@\n+{leaked}\n");
        assert!(extract_added_diff_lines(&diff_adding).contains(&leaked));
    }

    #[cfg(unix)]
    #[test]
    fn resolves_betterleaks_dynamically_from_mise_go_installs() {
        use std::os::unix::fs::PermissionsExt;

        let home = make_temp_dir("mise-bl");
        assert_eq!(resolve_betterleaks_in_home(&home), None);

        let go_bin_dir = home.join(".local/share/mise/installs/go/1.99.0/bin");
        fs::create_dir_all(&go_bin_dir).unwrap();
        let bl = go_bin_dir.join("betterleaks");
        fs::write(&bl, "#!/bin/sh\nexit 0\n").unwrap();
        // Non-executable file must be ignored
        assert_eq!(resolve_betterleaks_in_home(&home), None);

        let mut perms = fs::metadata(&bl).unwrap().permissions();
        perms.set_mode(0o755);
        fs::set_permissions(&bl, perms).unwrap();
        assert_eq!(resolve_betterleaks_in_home(&home), Some(bl));

        // ~/.local/bin/betterleaks takes priority when executable
        let local_dir = home.join(".local/bin");
        fs::create_dir_all(&local_dir).unwrap();
        let local_bl = local_dir.join("betterleaks");
        fs::write(&local_bl, "#!/bin/sh\nexit 0\n").unwrap();
        let mut lperms = fs::metadata(&local_bl).unwrap().permissions();
        lperms.set_mode(0o755);
        fs::set_permissions(&local_bl, lperms).unwrap();
        assert_eq!(resolve_betterleaks_in_home(&home), Some(local_bl));

        let _ = fs::remove_dir_all(&home);
    }

    #[test]
    fn rejects_duplicate_action_flag() {
        let err = parse_args(["--action", "readOnly", "--action", "forcePush"].map(String::from))
            .unwrap_err();
        assert!(err.contains("duplicate --action"));
    }

    #[test]
    fn extracts_decision_string_from_lean_json() {
        let json = r#"{"decision":"force_ask","allowed":false,"missing_facts":["humanApproved"]}"#;
        assert_eq!(
            extract_json_string(json, "decision").as_deref(),
            Some("force_ask")
        );
        assert_eq!(extract_json_string(json, "missing"), None);
    }

    #[test]
    fn rejects_duplicate_value_flags() {
        for (flag, v1, v2) in [
            ("--repo", "/tmp/a", "/tmp/b"),
            ("--lean-bin", "/bin/a", "/bin/b"),
            ("--executor-harness", "dsh", "gemini"),
            ("--pr-author-harness", "gemini", "agy"),
        ] {
            let err = parse_args(["--action", "readOnly", flag, v1, flag, v2].map(String::from))
                .unwrap_err();
            assert!(err.contains("duplicate"), "flag={flag}, err={err}");
        }
    }

    #[test]
    fn blank_or_alias_harness_flags_fail_closed() {
        for flag in [
            "--executor-harness",
            "--pr-author-harness",
            "--contributor-harness",
        ] {
            for bad in ["", "   ", "antigravity", "deepseek-harness", "gemini-task"] {
                let err = parse_args(["--action", "prApproveOrMerge", flag, bad].map(String::from));
                assert!(err.is_err(), "flag={flag} bad={bad}");
            }
        }
        let cfg = parse_args(["--action", "prApproveOrMerge"].map(String::from)).unwrap();
        assert_eq!(cfg.executor_harness, None);
        assert!(cfg.contributor_harnesses.is_empty());
        assert!(!cfg.review_covers_head);
    }

    #[cfg(unix)]
    #[test]
    fn resolve_betterleaks_config_rejects_symlinks() {
        use std::os::unix::fs::symlink;

        let dir = make_temp_dir("cfg-symlink");
        let outside = make_temp_dir("cfg-outside");
        let target = outside.join("evil.toml");
        fs::write(&target, "title = \"evil\"\n").unwrap();
        symlink(&target, dir.join(".betterleaks.toml")).unwrap();

        assert!(resolve_betterleaks_config(&dir).is_err());

        let _ = fs::remove_dir_all(&dir);
        let _ = fs::remove_dir_all(&outside);
    }

    #[test]
    fn read_regular_untracked_file_rejects_symlinks_traversal_and_oversized() {
        let repo = make_temp_dir("untracked-repo");
        let outside = make_temp_dir("untracked-outside");
        let secret = outside.join("secret.txt");
        fs::write(&secret, "top-secret").unwrap();

        #[cfg(unix)]
        {
            use std::os::unix::fs::symlink;

            // Direct leaf symlink is rejected.
            symlink(&secret, repo.join("leaf-link.txt")).unwrap();
            assert_eq!(
                read_regular_untracked_file(&repo, Path::new("leaf-link.txt"), 1024),
                None
            );

            // Parent directory symlink is rejected.
            symlink(&outside, repo.join("dir-link")).unwrap();
            assert_eq!(
                read_regular_untracked_file(&repo, Path::new("dir-link/secret.txt"), 1024),
                None
            );
        }

        // Parent traversal is rejected.
        assert_eq!(
            read_regular_untracked_file(&repo, Path::new("../secret.txt"), 1024),
            None
        );

        // Oversized regular file is rejected.
        fs::write(repo.join("big.txt"), vec![b'a'; 64]).unwrap();
        assert_eq!(
            read_regular_untracked_file(&repo, Path::new("big.txt"), 32),
            None
        );

        // Normal regular file within budget succeeds.
        assert_eq!(
            read_regular_untracked_file(&repo, Path::new("big.txt"), 64),
            Some(vec![b'a'; 64])
        );

        let _ = fs::remove_dir_all(&repo);
        let _ = fs::remove_dir_all(&outside);
    }

    #[test]
    fn json_parsers_and_verdict_consistency_fail_closed() {
        assert_eq!(extract_json_bool(r#"{"allowed":trueish}"#, "allowed"), None);
        assert_eq!(
            extract_json_bool(r#"{"allowed":falsehood}"#, "allowed"),
            None
        );
        assert_eq!(
            extract_json_bool(r#"{"allowed": true }"#, "allowed"),
            Some(true)
        );

        assert_eq!(
            extract_json_string_array(r#"{"missing_facts": ["a,b", "c\"d"]}"#, "missing_facts"),
            Some(vec!["a,b".to_string(), "c\"d".to_string()])
        );
        assert_eq!(
            extract_json_string_array(r#"{"missing_facts": []}"#, "missing_facts"),
            Some(vec![])
        );
        assert_eq!(
            extract_json_string_array(r#"{"missing_facts": [123]}"#, "missing_facts"),
            None
        );
        assert_eq!(
            extract_json_string_array(r#"{"missing_facts": ["unterminated]}"#, "missing_facts"),
            None
        );

        let mut notes = Vec::new();
        assert!(
            parse_lean_verdict(
                0,
                r#"{"decision":"deny","allowed":true,"missing_facts":[]}"#,
                &mut notes,
            )
            .is_err()
        );
        assert!(
            parse_lean_verdict(
                1,
                r#"{"decision":"allow","allowed":true,"missing_facts":[]}"#,
                &mut notes,
            )
            .is_err()
        );
        assert!(
            parse_lean_verdict(
                0,
                r#"{"decision":"allow","allowed":true,"missing_facts":["humanApproved"]}"#,
                &mut notes,
            )
            .is_err()
        );
        assert!(
            parse_lean_verdict(
                1,
                r#"{"decision":"force_ask","allowed":false,"missing_facts":[]}"#,
                &mut notes,
            )
            .is_err()
        );
        let (allowed, decision, missing) = parse_lean_verdict(
            1,
            r#"{"decision":"force_ask","allowed":false,"missing_facts":["humanApproved"]}"#,
            &mut notes,
        )
        .unwrap();
        assert!(!allowed);
        assert_eq!(decision, "force_ask");
        assert_eq!(missing, vec!["humanApproved".to_string()]);
    }

    #[cfg(unix)]
    #[test]
    fn scan_does_not_run_repo_controlled_diff_helpers() {
        use std::os::unix::fs::PermissionsExt;

        let repo = make_temp_dir("ext-diff");
        run_git(&repo, &["init", "-q"]).unwrap();
        fs::write(repo.join("a.txt"), "hello\n").unwrap();
        run_git(&repo, &["add", "a.txt"]).unwrap();
        run_git(
            &repo,
            &[
                "-c",
                "user.name=test",
                "-c",
                "user.email=test@example.invalid",
                "commit",
                "-qm",
                "init",
            ],
        )
        .unwrap();

        let marker = repo.join("marker");
        let helper = repo.join("helper.sh");
        fs::write(&helper, format!("#!/bin/sh\ntouch {}\n", marker.display())).unwrap();
        fs::set_permissions(&helper, fs::Permissions::from_mode(0o755)).unwrap();
        run_git(
            &repo,
            &["config", "diff.external", helper.to_str().unwrap()],
        )
        .unwrap();
        fs::write(repo.join("a.txt"), "changed\n").unwrap();

        let mut notes = Vec::new();
        let _ = scan_git_repo(&repo, &mut notes);
        assert!(!marker.exists(), "repo-controlled diff helper must not run");

        let _ = fs::remove_dir_all(&repo);
    }

    #[test]
    fn audit_log_path_resolution_respects_opt_out_and_xdg() {
        assert_eq!(
            resolve_audit_log_path_from(Some("off"), Some("/xdg"), Some("/example-home")),
            None
        );
        assert_eq!(
            resolve_audit_log_path_from(Some("0"), None, Some("/example-home")),
            None
        );
        assert_eq!(
            resolve_audit_log_path_from(
                Some("/tmp/custom.jsonl"),
                Some("/xdg"),
                Some("/example-home")
            ),
            Some(PathBuf::from("/tmp/custom.jsonl"))
        );
        assert_eq!(
            resolve_audit_log_path_from(None, Some("/xdg"), Some("/example-home")),
            Some(PathBuf::from("/xdg/policy-guard/audit.jsonl"))
        );
        assert_eq!(
            resolve_audit_log_path_from(None, None, Some("/example-home")),
            Some(PathBuf::from(
                "/example-home/.local/state/policy-guard/audit.jsonl"
            ))
        );
        assert_eq!(resolve_audit_log_path_from(None, None, None), None);
    }

    #[test]
    fn audit_log_jsonl_supports_optional_repo_and_head_sha() {
        let sha = "0123456789abcdef0123456789abcdef01234567";
        let with_ctx = format_audit_jsonl_with_context(
            1700000000,
            "allow",
            true,
            "prApproveOrMerge",
            &[],
            1.234,
            0.5,
            Some("policy-guard"),
            Some(sha),
        );
        assert!(with_ctx.contains("\"repo\":\"policy-guard\""));
        assert!(with_ctx.contains(&format!("\"head_sha\":\"{sha}\"")));

        let invalid_sha = format_audit_jsonl_with_context(
            1700000000,
            "allow",
            true,
            "deploy",
            &[],
            1.0,
            0.5,
            Some("policy-guard"),
            Some("not-a-sha"),
        );
        assert!(invalid_sha.contains("\"repo\":\"policy-guard\""));
        assert!(!invalid_sha.contains("\"head_sha\""));

        assert_eq!(
            sanitize_repo_label(Path::new("/tmp/some/nested/my-repo")),
            Some("my-repo".to_string())
        );
    }

    #[test]
    fn audit_log_jsonl_is_redacted_and_appends() {
        let missing = vec!["humanApproved".to_string()];
        let line = format_audit_jsonl(
            1700000000,
            "force_ask",
            false,
            "deploy",
            &missing,
            12.345,
            4.5,
        );
        assert!(line.contains("\"source\":\"policy-guard\""));
        assert!(line.contains("\"decision\":\"force_ask\""));
        assert!(line.contains("\"action\":\"deploy\""));
        assert!(line.contains("\"missing_facts\":[\"humanApproved\"]"));
        assert!(!line.contains("\"repo\""));
        assert!(!line.contains("\"head_sha\""));
        assert!(!line.contains("notes"));
        assert!(!line.contains("secret"));

        let tmp = env::temp_dir().join(format!("pg-audit-test-{}.jsonl", std::process::id()));
        let _ = fs::remove_file(&tmp);
        append_audit_line(&tmp, &line);
        append_audit_line(&tmp, &line);
        let content = fs::read_to_string(&tmp).expect("read temp audit log");
        let _ = fs::remove_file(&tmp);
        assert_eq!(content.lines().count(), 2);
    }

    #[test]
    fn portability_home_dir_supports_userprofile_fallback_on_windows() {
        assert_eq!(
            home_dir_from(
                Some(OsStr::new("/example-home")),
                Some(OsStr::new(r"C:\Users\example")),
                true,
            ),
            Some(PathBuf::from("/example-home"))
        );
        assert_eq!(
            home_dir_from(None, Some(OsStr::new(r"C:\Users\example")), true),
            Some(PathBuf::from(r"C:\Users\example"))
        );
        assert_eq!(
            home_dir_from(
                Some(OsStr::new("")),
                Some(OsStr::new(r"C:\Users\example")),
                true,
            ),
            Some(PathBuf::from(r"C:\Users\example"))
        );
        assert_eq!(
            home_dir_from(None, Some(OsStr::new(r"C:\Users\example")), false),
            None
        );
    }

    #[test]
    fn portability_resolve_lean_bin_uses_sibling_and_exe_suffix() {
        let dir = make_temp_dir("lean-sibling");
        let exe_dir = dir.join("bin");
        fs::create_dir_all(&exe_dir).unwrap();
        let fake_self = exe_dir.join("policy-guard");
        let lean_exe = exe_dir.join("policy-guard-lean.exe");
        fs::write(&lean_exe, b"stub").unwrap();
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            let mut perms = fs::metadata(&lean_exe).unwrap().permissions();
            perms.set_mode(0o755);
            fs::set_permissions(&lean_exe, perms).unwrap();
        }

        // Windows resolution finds sibling `.exe` binary without hardcoded workspace paths.
        let resolved_win = resolve_lean_bin_from(None, None, Some(&fake_self), None, None, true)
            .expect("resolve sibling .exe");
        assert_eq!(resolved_win, lean_exe);

        // Non-Windows resolution ignores `.exe` when searching bare name, then succeeds when bare exists.
        assert!(resolve_lean_bin_from(None, None, Some(&fake_self), None, None, false).is_err());
        let lean_unix = exe_dir.join("policy-guard-lean");
        fs::write(&lean_unix, b"stub").unwrap();
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            let mut perms = fs::metadata(&lean_unix).unwrap().permissions();
            perms.set_mode(0o755);
            fs::set_permissions(&lean_unix, perms).unwrap();
        }
        let resolved_unix = resolve_lean_bin_from(None, None, Some(&fake_self), None, None, false)
            .expect("resolve sibling unix bin");
        assert_eq!(resolved_unix, lean_unix);

        let _ = fs::remove_dir_all(&dir);
    }
}
