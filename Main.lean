import PolicyGuard

open PolicyGuard

private def parseAction : String → Option Action
  | "commitPush" => some .commitPush
  | "forcePush" => some .forcePush
  | "historyRewrite" => some .historyRewrite
  | "deploy" => some .deploy
  | "externalPublish" => some .externalPublish
  | "destructiveDelete" => some .destructiveDelete
  | "secretExport" => some .secretExport
  | "paidAction" => some .paidAction
  | "mcpAdd" => some .mcpAdd
  | "mcpReduce" => some .mcpReduce
  | "readOnly" => some .readOnly
  | "prApproveOrMerge" => some .prApproveOrMerge
  | "publicPushSanitization" => some .publicPushSanitization
  | _ => none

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
    , "  prApproveOrMerge, publicPushSanitization"
    , "Flags:"
    , "  --public"
    , "  --betterleaks-passed"
    , "  --sanitized-passed"
    , "  --author-anonymous"
    , "  --tests-passed"
    , "  --test-files-changed"
    , "  --expectations-intact"
    , "  --human-approved"
    , "  --different-harness"
    , "  --recoverable"
    ]

private partial def parseArgs (args : List String) (act : Option Action) (facts : Facts) :
    Except String (Option Action × Facts) :=
  match args with
  | [] => .ok (act, facts)
  | "-h" :: _ | "--help" :: _ => .ok (none, facts)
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
  | "--different-harness" :: rest => parseArgs rest act { facts with differentHarness := true }
  | "--recoverable" :: rest => parseArgs rest act { facts with recoverable := true }
  | flag :: _ => .error s!"unknown flag: {flag}"

def main (args : List String) : IO UInt32 := do
  if args.contains "-h" || args.contains "--help" then
    IO.println usage
    return 0
  match parseArgs args none {} with
  | .error msg =>
    IO.eprintln s!"error: {msg}"
    IO.eprintln usage
    return 2
  | .ok (none, _) =>
    IO.eprintln "error: --action <name> is required"
    IO.eprintln usage
    return 2
  | .ok (some a, f) =>
    let missing := missingFacts a f
    let dec := decide a f
    let ok := allowed a f
    IO.println (formatJson dec ok missing)
    return if ok then 0 else 1
