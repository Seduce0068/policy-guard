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
    , "  --review-covers-head"
    , "  --recoverable"
    , "  --creator-preflight-project"
    , "  --masters-path-target"
    ]

private inductive ParseResult where
  | help
  | eval (action : Option Action) (facts : Facts)

private def parseArgs (args : List String) (act : Option Action) (facts : Facts) :
    Except String ParseResult :=
  match args with
  | [] => .ok (.eval act facts)
  | "-h" :: _ | "--help" :: _ => .ok .help
  | "--action" :: val :: rest =>
    if act.isSome then
      .error "duplicate --action flag"
    else
      match parseAction val with
      | some a => parseArgs rest (some a) facts
      | none => .error s!"unknown action: {val}"
  | ["--action"] => .error "missing value for --action"
  | "--public" :: rest => parseArgs rest act { facts with repoIsPublic := true }
  | "--betterleaks-passed" :: rest => parseArgs rest act { facts with betterleaksPassed := true }
  | "--sanitized-passed" :: rest => parseArgs rest act { facts with sanitizedPassed := true }
  | "--author-anonymous" :: rest => parseArgs rest act { facts with authorAnonymous := true }
  | "--tests-passed" :: rest => parseArgs rest act { facts with testsPassed := true }
  | "--test-files-changed" :: rest => parseArgs rest act { facts with testFilesChanged := true }
  | "--expectations-intact" :: rest => parseArgs rest act { facts with expectationsIntact := true }
  | "--human-approved" :: rest => parseArgs rest act { facts with humanApproved := true }
  | "--executor-harness" :: val :: rest =>
    if facts.executorHarness.isSome then
      .error "duplicate --executor-harness flag"
    else
      match parseHarness val with
      | some h => parseArgs rest act { facts with executorHarness := some h }
      | none => .error s!"unknown or non-canonical harness: {val}"
  | ["--executor-harness"] => .error "missing value for --executor-harness"
  | "--contributor-harness" :: val :: rest =>
    match parseHarness val with
    | some h =>
      parseArgs rest act
        { facts with contributorHarnesses := facts.contributorHarnesses ++ [h] }
    | none => .error s!"unknown or non-canonical harness: {val}"
  | ["--contributor-harness"] => .error "missing value for --contributor-harness"
  | "--review-covers-head" :: rest =>
    parseArgs rest act { facts with reviewCoversHead := true }
  | "--recoverable" :: rest => parseArgs rest act { facts with recoverable := true }
  | "--creator-preflight-project" :: rest =>
    parseArgs rest act { facts with creatorPreflightProject := true }
  | "--masters-path-target" :: rest =>
    parseArgs rest act { facts with masterPathTarget := true }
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
