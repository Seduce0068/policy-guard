import PolicyGuard

open PolicyGuard

private def escapeJsonString (s : String) : String :=
  s.foldl
    (fun acc c =>
      match c with
      | '"' => acc ++ "\\\""
      | '\\' => acc ++ "\\\\"
      | '\n' => acc ++ "\\n"
      | '\r' => acc ++ "\\r"
      | '\t' => acc ++ "\\t"
      | _ => acc.push c)
    ""

private def decisionToString : Decision → String
  | .allow => "allow"
  | .forceAsk => "force_ask"
  | .deny => "deny"

private def formatJson (dec : Decision) (isAllowed : Bool) (missing : List String) : String :=
  let decisionStr := decisionToString dec
  let allowedStr := if isAllowed then "true" else "false"
  let items := missing.map (fun m => "\"" ++ escapeJsonString m ++ "\"")
  let arr := "[" ++ String.intercalate "," items ++ "]"
  "{\"decision\":\"" ++ decisionStr ++ "\",\"allowed\":" ++ allowedStr ++
    ",\"missing_facts\":" ++ arr ++ "}"

private def usage : String :=
  String.intercalate "\n"
    [ "Usage: policy-guard-lean --action <name> [flags]"
    , "Actions:"
    , "  commitPush, forcePush, historyRewrite, deploy, externalPublish,"
    , "  destructiveDelete, secretExport, paidAction, mcpAdd, mcpReduce, readOnly,"
    , "  prApproveOrMerge, publicPushSanitization, creatorMasterWrite"
    , "Flags:"
    , "  --public"
    , "  --betterleaks-passed"
    , "  --sanitized-passed"
    , "  --author-anonymous"
    , "  --tests-passed"
    , "  --test-files-changed"
    , "  --expectations-intact"
    , "  --human-approved"
    , "  --executor-harness <name>    Canonical harness: dsh|agy|opencode|gemini|human|claude|bot"
    , "  --contributor-harness <name> Repeatable canonical PR contributor harness"
    , "  --extra-allowed-harnesses <csv> Optional extra harness tokens (e.g. copilot)"
    , "  --review-covers-head"
    , "  --recoverable"
    , "  --creator-preflight-project"
    , "  --masters-path-target"
    ]

private inductive ParseResult where
  | help
  | eval (action : Option Action) (facts : Facts)

private def parseExtraHarnesses (raw : String) : Except String (List String) :=
  let trimmed := raw.trimAscii.toString
  if trimmed.isEmpty then
    .ok []
  else
    let parts := trimmed.splitOn ","
    parts.foldlM (fun acc part =>
      let tok := part.trimAscii.toString
      if !isValidExtraHarnessToken tok then
        .error s!"invalid --extra-allowed-harnesses token: {tok}"
      else if isForbiddenHarnessAlias tok then
        .error s!"forbidden alias in --extra-allowed-harnesses: {tok}"
      else
        let norm := tok.toLower
        if acc.contains norm then .ok acc else .ok (acc ++ [norm])
    ) []

private def parseArgs
    (args : List String)
    (act : Option Action)
    (facts : Facts)
    (rawExec : Option String := none)
    (rawContribs : List String := [])
    (extraHarnesses : List String := [])
    (extraFlagSeen : Bool := false) :
    Except String ParseResult :=
  match args with
  | [] => do
    let execH ← match rawExec with
      | none => .ok none
      | some v =>
        match parseHarnessWithExtras extraHarnesses v with
        | some h => .ok (some h)
        | none => .error s!"unknown or non-canonical harness: {v}"
    let contribH ← rawContribs.foldlM (fun acc v =>
      match parseHarnessWithExtras extraHarnesses v with
      | some h => .ok (acc ++ [h])
      | none => .error s!"unknown or non-canonical harness: {v}"
    ) []
    .ok (.eval act { facts with executorHarness := execH, contributorHarnesses := contribH })
  | "-h" :: _ | "--help" :: _ => .ok .help
  | "--action" :: val :: rest =>
    if act.isSome then
      .error "duplicate --action flag"
    else
      match parseAction val with
      | some a => parseArgs rest (some a) facts rawExec rawContribs extraHarnesses extraFlagSeen
      | none => .error s!"unknown action: {val}"
  | ["--action"] => .error "missing value for --action"
  | "--public" :: rest =>
    parseArgs rest act { facts with repoIsPublic := true } rawExec rawContribs extraHarnesses extraFlagSeen
  | "--betterleaks-passed" :: rest =>
    parseArgs rest act { facts with betterleaksPassed := true } rawExec rawContribs extraHarnesses extraFlagSeen
  | "--sanitized-passed" :: rest =>
    parseArgs rest act { facts with sanitizedPassed := true } rawExec rawContribs extraHarnesses extraFlagSeen
  | "--author-anonymous" :: rest =>
    parseArgs rest act { facts with authorAnonymous := true } rawExec rawContribs extraHarnesses extraFlagSeen
  | "--tests-passed" :: rest =>
    parseArgs rest act { facts with testsPassed := true } rawExec rawContribs extraHarnesses extraFlagSeen
  | "--test-files-changed" :: rest =>
    parseArgs rest act { facts with testFilesChanged := true } rawExec rawContribs extraHarnesses extraFlagSeen
  | "--expectations-intact" :: rest =>
    parseArgs rest act { facts with expectationsIntact := true } rawExec rawContribs extraHarnesses extraFlagSeen
  | "--human-approved" :: rest =>
    parseArgs rest act { facts with humanApproved := true } rawExec rawContribs extraHarnesses extraFlagSeen
  | "--executor-harness" :: val :: rest =>
    if rawExec.isSome then
      .error "duplicate --executor-harness flag"
    else
      parseArgs rest act facts (some val) rawContribs extraHarnesses extraFlagSeen
  | ["--executor-harness"] => .error "missing value for --executor-harness"
  | "--contributor-harness" :: val :: rest =>
    parseArgs rest act facts rawExec (rawContribs ++ [val]) extraHarnesses extraFlagSeen
  | ["--contributor-harness"] => .error "missing value for --contributor-harness"
  | "--extra-allowed-harnesses" :: val :: rest =>
    if extraFlagSeen then
      .error "duplicate --extra-allowed-harnesses flag"
    else if val.startsWith "-" then
      .error s!"invalid --extra-allowed-harnesses value: {val}"
    else
      match parseExtraHarnesses val with
      | .ok extras => parseArgs rest act facts rawExec rawContribs extras true
      | .error msg => .error msg
  | ["--extra-allowed-harnesses"] => .error "missing value for --extra-allowed-harnesses"
  | "--review-covers-head" :: rest =>
    parseArgs rest act { facts with reviewCoversHead := true } rawExec rawContribs extraHarnesses extraFlagSeen
  | "--recoverable" :: rest =>
    parseArgs rest act { facts with recoverable := true } rawExec rawContribs extraHarnesses extraFlagSeen
  | "--creator-preflight-project" :: rest =>
    parseArgs rest act { facts with creatorPreflightProject := true } rawExec rawContribs extraHarnesses extraFlagSeen
  | "--masters-path-target" :: rest =>
    parseArgs rest act { facts with masterPathTarget := true } rawExec rawContribs extraHarnesses extraFlagSeen
  | flag :: _ => .error s!"unknown flag: {flag}"

def main (args : List String) : IO UInt32 := do
  match parseArgs args none {} with
  | .error msg =>
    IO.eprintln s!"error: {msg}"
    IO.eprintln usage
    return 2
  | .ok .help =>
    IO.println usage
    return 0
  | .ok (.eval none _) =>
    IO.eprintln "error: --action <name> is required"
    IO.eprintln usage
    return 2
  | .ok (.eval (some a) f) =>
    let missing := missingFacts a f
    let dec := decide a f
    let ok := allowed a f
    IO.println (formatJson dec ok missing)
    return if ok then 0 else 1
