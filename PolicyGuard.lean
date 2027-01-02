namespace PolicyGuard

/-- Actions governed by the policy guardrail. -/
inductive Action where
  | commitPush
  | forcePush
  | historyRewrite
  | deploy
  | externalPublish
  | destructiveDelete
  | secretExport
  | paidAction
  | mcpAdd
  | mcpReduce
  | readOnly
  | prApproveOrMerge
  | publicPushSanitization
  | creatorMasterWrite
  deriving Repr, DecidableEq, Inhabited

/-- Canonical CLI name for each governed action. -/
def actionName : Action → String
  | .commitPush => "commitPush"
  | .forcePush => "forcePush"
  | .historyRewrite => "historyRewrite"
  | .deploy => "deploy"
  | .externalPublish => "externalPublish"
  | .destructiveDelete => "destructiveDelete"
  | .secretExport => "secretExport"
  | .paidAction => "paidAction"
  | .mcpAdd => "mcpAdd"
  | .mcpReduce => "mcpReduce"
  | .readOnly => "readOnly"
  | .prApproveOrMerge => "prApproveOrMerge"
  | .publicPushSanitization => "publicPushSanitization"
  | .creatorMasterWrite => "creatorMasterWrite"

/-- Parses a canonical CLI action name into an `Action` (fail-closed on unknown names). -/
def parseAction : String → Option Action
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
  | "creatorMasterWrite" => some .creatorMasterWrite
  | _ => none

/-- Unified enforcement decision derived from `(Action, Facts)`. -/
inductive Decision where
  | allow
  | forceAsk
  | deny
  deriving Repr, DecidableEq, Inhabited

/-- Canonical harness identities aligned with `Seduce0068/workflows` `pr-harness-guard.yml`,
    plus optional caller-declared non-alias `extra` tokens via `--extra-allowed-harnesses`. -/
inductive Harness where
  | dsh
  | agy
  | opencode
  | gemini
  | human
  | claude
  | bot
  | extra (name : String)
  deriving Repr, DecidableEq, Inhabited

/-- Canonical CLI token for each harness. -/
def harnessName : Harness → String
  | .dsh => "dsh"
  | .agy => "agy"
  | .opencode => "opencode"
  | .gemini => "gemini"
  | .human => "human"
  | .claude => "claude"
  | .bot => "bot"
  | .extra name => name

/-- Parses canonical harness tokens (trimmed, case-insensitive, fail-closed on aliases/unknowns). -/
def parseHarness (s : String) : Option Harness :=
  match s.trimAscii.toString.toLower with
  | "dsh" => some .dsh
  | "agy" => some .agy
  | "opencode" => some .opencode
  | "gemini" => some .gemini
  | "human" => some .human
  | "claude" => some .claude
  | "bot" => some .bot
  | _ => none

/-- Forbidden non-canonical harness aliases that must never be permitted via `--extra-allowed-harnesses`. -/
def forbiddenHarnessAliasKeys : List String :=
  [ "codex", "antigravity", "antigravitycli", "claudecode", "deepseek"
  , "deepseekharness", "geminitask", "opencode", "dsh", "agy"
  , "gemini", "human", "claude", "bot" ]

/-- Normalizes a harness token by trimming, lowercasing, and stripping `-`/`_` separators. -/
def normalizeHarnessKey (s : String) : String :=
  String.ofList (s.trimAscii.toString.toLower.toList.filter (fun c => c != '-' && c != '_'))

/-- Returns true if `s` is not an exact canonical token and collides with any canonical name
    or known forbidden alias after stripping `-`/`_` separators. -/
def isForbiddenHarnessAlias (s : String) : Bool :=
  match parseHarness s with
  | some _ => false
  | none => forbiddenHarnessAliasKeys.contains (normalizeHarnessKey s)

/-- Returns true if a caller-declared extra harness token starts with ASCII alphanumeric
    and contains only ASCII alphanumeric characters, `_`, or `-`. -/
def isValidExtraHarnessToken (s : String) : Bool :=
  match s.toList with
  | [] => false
  | first :: rest =>
    let isAlnum (c : Char) : Bool := c.isAlphanum && c.toNat < 128
    let isTokenChar (c : Char) : Bool := isAlnum c || c == '_' || c == '-'
    isAlnum first && rest.all isTokenChar

/-- Parses canonical harness tokens plus caller-declared extra tokens (fail-closed otherwise). -/
def parseHarnessWithExtras (extras : List String) (s : String) : Option Harness :=
  match parseHarness s with
  | some h => some h
  | none =>
    let norm := s.trimAscii.toString.toLower
    if isForbiddenHarnessAlias norm then none
    else if extras.contains norm then some (.extra norm)
    else none

/-- Deterministic Boolean facts collected from the repository and caller flags. -/
structure Facts where
  repoIsPublic : Bool := false
  betterleaksPassed : Bool := false
  sanitizedPassed : Bool := false
  authorAnonymous : Bool := false
  testsPassed : Bool := false
  testFilesChanged : Bool := false
  expectationsIntact : Bool := false
  humanApproved : Bool := false
  recoverable : Bool := false
  executorHarness : Option Harness := none
  contributorHarnesses : List Harness := []
  reviewCoversHead : Bool := false
  creatorPreflightProject : Bool := false
  masterPathTarget : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- Pure separation-of-duties predicate: non-human executors cannot approve contributor work. -/
def contributorExclusion (executor : Harness) (contributors : List Harness) : Bool :=
  if executor = .human then true else !decide (executor ∈ contributors)

/-- True when a non-human executor is recorded among PR contributors. -/
def nonHumanContributorConflict (f : Facts) : Bool :=
  match f.executorHarness with
  | none => false
  | some executor => !contributorExclusion executor f.contributorHarnesses

/-- Human executor break-glass exempts self-contribution but not freshness checks. -/
def humanBreakGlass (f : Facts) : Bool :=
  match f.executorHarness with
  | some .human => true
  | _ => false

/-- Returns the list of missing required fact names for `(a, f)`. -/
def missingFacts (a : Action) (f : Facts) : List String :=
  match a with
  | .commitPush =>
    let pubMissing :=
      if f.repoIsPublic then
        (if f.betterleaksPassed then [] else ["betterleaksPassed"]) ++
        (if f.sanitizedPassed then [] else ["sanitizedPassed"]) ++
        (if f.authorAnonymous then [] else ["authorAnonymous"])
      else []
    let testMissing :=
      if f.testFilesChanged then
        if f.expectationsIntact then [] else ["expectationsIntact"]
      else []
    pubMissing ++ testMissing
  | .forcePush
  | .historyRewrite
  | .destructiveDelete =>
    if f.humanApproved || f.recoverable then [] else ["humanApproved"]
  | .externalPublish
  | .secretExport
  | .paidAction
  | .mcpAdd =>
    if f.humanApproved then [] else ["humanApproved"]
  | .deploy =>
    (if f.testsPassed then [] else ["testsPassed"]) ++
    (if f.betterleaksPassed then [] else ["betterleaksPassed"]) ++
    (if f.humanApproved then [] else ["humanApproved"])
  | .mcpReduce
  | .readOnly => []
  | .prApproveOrMerge =>
    let executorMissing :=
      match f.executorHarness with
      | none => ["executorHarness"]
      | some _ => []
    executorMissing ++
      (if f.contributorHarnesses.isEmpty then ["contributorHarnesses"] else []) ++
      (if nonHumanContributorConflict f then ["contributorExclusion"] else []) ++
      (if f.testsPassed then [] else ["testsPassed"]) ++
      (if f.reviewCoversHead then [] else ["reviewCoversHead"])
  | .publicPushSanitization =>
    if f.sanitizedPassed then [] else ["sanitizedPassed"]
  | .creatorMasterWrite =>
    if f.creatorPreflightProject && f.masterPathTarget then ["mastersReadOnly"] else []

/-- An action is allowed iff no required facts are missing. -/
def allowed (a : Action) (f : Facts) : Bool :=
  (missingFacts a f).isEmpty

/-- Authoritative enforcement decision for `(a, f)`. -/
def decide (a : Action) (f : Facts) : Decision :=
  if (missingFacts a f).isEmpty then
    .allow
  else
    match a with
    | .commitPush =>
      if f.repoIsPublic && !f.betterleaksPassed then .deny else .forceAsk
    | .deploy =>
      if !f.betterleaksPassed then .deny else .forceAsk
    | .publicPushSanitization => .deny
    | .prApproveOrMerge =>
      if nonHumanContributorConflict f then .deny else .forceAsk
    | .creatorMasterWrite =>
      if f.creatorPreflightProject && f.masterPathTarget then .deny else .forceAsk
    | _ => .forceAsk

theorem allowed_iff_no_missing (a : Action) (f : Facts) :
    allowed a f = true ↔ missingFacts a f = [] := by
  unfold allowed
  cases h : missingFacts a f <;> simp

theorem decide_allow_iff_no_missing (a : Action) (f : Facts) :
    decide a f = .allow ↔ missingFacts a f = [] := by
  unfold decide
  cases h : missingFacts a f with
  | nil => simp
  | cons _ _ =>
    cases a with
    | commitPush =>
      cases f.repoIsPublic <;> cases f.betterleaksPassed <;> simp
    | deploy =>
      cases f.betterleaksPassed <;> simp
    | prApproveOrMerge =>
      by_cases hc : nonHumanContributorConflict f = true
      · simp [hc]
      · have hcf : nonHumanContributorConflict f = false := by
          cases h : nonHumanContributorConflict f <;> simp_all
        simp [hcf]
    | creatorMasterWrite =>
      cases hp : f.creatorPreflightProject <;> cases hm : f.masterPathTarget <;>
        simp [missingFacts, hp, hm] at h ⊢
    | _ => simp

theorem forcePush_requires_human_or_recoverable (f : Facts) :
    allowed .forcePush f = true → f.humanApproved = true ∨ f.recoverable = true := by
  unfold allowed missingFacts
  cases f.humanApproved <;> cases f.recoverable <;> simp

theorem secretExport_requires_human (f : Facts) :
    allowed .secretExport f = true → f.humanApproved = true := by
  unfold allowed missingFacts
  cases f.humanApproved <;> simp

theorem paidAction_requires_human (f : Facts) :
    allowed .paidAction f = true → f.humanApproved = true := by
  unfold allowed missingFacts
  cases f.humanApproved <;> simp

theorem destructiveDelete_requires_human_or_recoverable (f : Facts) :
    allowed .destructiveDelete f = true → f.humanApproved = true ∨ f.recoverable = true := by
  unfold allowed missingFacts
  cases f.humanApproved <;> cases f.recoverable <;> simp

theorem historyRewrite_requires_human_or_recoverable (f : Facts) :
    allowed .historyRewrite f = true → f.humanApproved = true ∨ f.recoverable = true := by
  unfold allowed missingFacts
  cases f.humanApproved <;> cases f.recoverable <;> simp

theorem public_commitPush_requires_hygiene (f : Facts) :
    f.repoIsPublic = true → allowed .commitPush f = true →
      f.betterleaksPassed = true ∧ f.sanitizedPassed = true ∧ f.authorAnonymous = true := by
  intro hpub hallow
  unfold allowed missingFacts at hallow
  rw [hpub] at hallow
  cases h1 : f.betterleaksPassed <;>
    cases h2 : f.sanitizedPassed <;>
    cases h3 : f.authorAnonymous <;>
    cases h4 : f.testFilesChanged <;>
    cases h5 : f.expectationsIntact <;>
    simp_all

theorem test_change_requires_expectations_intact (f : Facts) :
    f.testFilesChanged = true → allowed .commitPush f = true →
      f.expectationsIntact = true := by
  intro htest hallow
  unfold allowed missingFacts at hallow
  rw [htest] at hallow
  cases h1 : f.repoIsPublic <;>
    cases h2 : f.betterleaksPassed <;>
    cases h3 : f.sanitizedPassed <;>
    cases h4 : f.authorAnonymous <;>
    cases h5 : f.expectationsIntact <;>
    simp_all

theorem contributorExclusion_irreflexive (h : Harness) (hnotHuman : h ≠ .human) :
    contributorExclusion h [h] = false := by
  simp [contributorExclusion, hnotHuman]

theorem prApproveOrMerge_requires_contributor_exclusion (f : Facts) :
    allowed .prApproveOrMerge f = true → nonHumanContributorConflict f = false := by
  intro hallow
  unfold allowed missingFacts at hallow
  cases h : nonHumanContributorConflict f
  · rfl
  · simp [h] at hallow

theorem contributor_exclusion_denies_self_approval (f : Facts) (h : Harness)
    (hexec : f.executorHarness = some h) (hcontrib : h ∈ f.contributorHarnesses)
    (hnotHuman : h ≠ .human) :
    decide .prApproveOrMerge f = .deny := by
  have hconf : nonHumanContributorConflict f = true := by
    simp [nonHumanContributorConflict, contributorExclusion, hexec, hnotHuman, hcontrib]
  unfold decide
  simp [missingFacts, hconf]

theorem prApproveOrMerge_allowed_implies_not_contributor (f : Facts) (h : Harness)
    (hexec : f.executorHarness = some h) (hnotHuman : h ≠ .human)
    (hallow : allowed .prApproveOrMerge f = true) :
    h ∉ f.contributorHarnesses := by
  have hconf := prApproveOrMerge_requires_contributor_exclusion f hallow
  intro hmem
  have htrue : nonHumanContributorConflict f = true := by
    simp [nonHumanContributorConflict, contributorExclusion, hexec, hnotHuman, hmem]
  rw [htrue] at hconf
  cases hconf

theorem prApproveOrMerge_conflict_false_not_deny (f : Facts)
    (hc : nonHumanContributorConflict f = false) :
    decide .prApproveOrMerge f ≠ .deny := by
  unfold decide
  by_cases hmiss : (missingFacts .prApproveOrMerge f).isEmpty
  · simp [hmiss]
  · simp [hmiss, hc]

theorem prApproveOrMerge_requires_tests_passed (f : Facts) :
    allowed .prApproveOrMerge f = true → f.testsPassed = true := by
  unfold allowed missingFacts
  cases f.testsPassed <;> simp

theorem prApproveOrMerge_requires_review_covers_head (f : Facts) :
    allowed .prApproveOrMerge f = true → f.reviewCoversHead = true := by
  unfold allowed missingFacts
  cases f.reviewCoversHead <;> simp

theorem prApproveOrMerge_human_break_glass_not_denied (f : Facts)
    (hexec : f.executorHarness = some .human) :
    decide .prApproveOrMerge f ≠ .deny := by
  unfold decide missingFacts
  simp [nonHumanContributorConflict, contributorExclusion, hexec]
  split <;> simp

theorem public_commitPush_no_betterleaks_denies (f : Facts) :
    f.repoIsPublic = true → f.betterleaksPassed = false → decide .commitPush f = .deny := by
  intro hpub hbl
  unfold decide missingFacts
  simp [hpub, hbl]

theorem deploy_requires_tests (f : Facts) :
    allowed .deploy f = true → f.testsPassed = true := by
  unfold allowed missingFacts
  cases f.testsPassed <;> cases f.betterleaksPassed <;> cases f.humanApproved <;> simp

theorem deploy_requires_betterleaks (f : Facts) :
    allowed .deploy f = true → f.betterleaksPassed = true := by
  unfold allowed missingFacts
  cases f.testsPassed <;> cases f.betterleaksPassed <;> cases f.humanApproved <;> simp

theorem deploy_requires_human (f : Facts) :
    allowed .deploy f = true → f.humanApproved = true := by
  unfold allowed missingFacts
  cases f.testsPassed <;> cases f.betterleaksPassed <;> cases f.humanApproved <;> simp

theorem externalPublish_requires_human (f : Facts) :
    allowed .externalPublish f = true → f.humanApproved = true := by
  unfold allowed missingFacts
  cases f.humanApproved <;> simp

theorem mcpAdd_requires_human (f : Facts) :
    allowed .mcpAdd f = true → f.humanApproved = true := by
  unfold allowed missingFacts
  cases f.humanApproved <;> simp

theorem deploy_no_betterleaks_denies (f : Facts) :
    f.betterleaksPassed = false → decide .deploy f = .deny := by
  intro hbl
  unfold decide missingFacts
  cases f.testsPassed <;> simp [hbl]

theorem deploy_without_tests_not_allowed (f : Facts) :
    f.testsPassed = false → decide .deploy f ≠ .allow := by
  intro h
  unfold decide missingFacts
  cases f.betterleaksPassed <;> cases f.humanApproved <;> simp [h]

theorem deploy_without_human_not_allowed (f : Facts) :
    f.humanApproved = false → decide .deploy f ≠ .allow := by
  intro h
  unfold decide missingFacts
  cases f.testsPassed <;> cases f.betterleaksPassed <;> simp [h]

theorem forcePush_without_human_or_recoverable_not_allowed (f : Facts) :
    f.humanApproved = false → f.recoverable = false → decide .forcePush f ≠ .allow := by
  intro h1 h2
  unfold decide missingFacts
  simp [h1, h2]

theorem destructiveDelete_without_human_or_recoverable_not_allowed (f : Facts) :
    f.humanApproved = false → f.recoverable = false → decide .destructiveDelete f ≠ .allow := by
  intro h1 h2
  unfold decide missingFacts
  simp [h1, h2]

theorem historyRewrite_without_human_or_recoverable_not_allowed (f : Facts) :
    f.humanApproved = false → f.recoverable = false → decide .historyRewrite f ≠ .allow := by
  intro h1 h2
  unfold decide missingFacts
  simp [h1, h2]

theorem recoverable_forcePush_allows (f : Facts) :
    f.recoverable = true → decide .forcePush f = .allow := by
  intro h
  unfold decide missingFacts
  simp [h]

theorem recoverable_destructiveDelete_allows (f : Facts) :
    f.recoverable = true → decide .destructiveDelete f = .allow := by
  intro h
  unfold decide missingFacts
  simp [h]

theorem recoverable_historyRewrite_allows (f : Facts) :
    f.recoverable = true → decide .historyRewrite f = .allow := by
  intro h
  unfold decide missingFacts
  simp [h]

theorem secretExport_without_human_not_allowed (f : Facts) :
    f.humanApproved = false → decide .secretExport f ≠ .allow := by
  intro h
  unfold decide missingFacts
  simp [h]

theorem paidAction_without_human_not_allowed (f : Facts) :
    f.humanApproved = false → decide .paidAction f ≠ .allow := by
  intro h
  unfold decide missingFacts
  simp [h]

theorem externalPublish_without_human_not_allowed (f : Facts) :
    f.humanApproved = false → decide .externalPublish f ≠ .allow := by
  intro h
  unfold decide missingFacts
  simp [h]

theorem mcpAdd_without_human_not_allowed (f : Facts) :
    f.humanApproved = false → decide .mcpAdd f ≠ .allow := by
  intro h
  unfold decide missingFacts
  simp [h]

theorem prApproveOrMerge_with_conflict_denies (f : Facts) :
    nonHumanContributorConflict f = true → decide .prApproveOrMerge f = .deny := by
  intro h
  unfold decide
  simp [missingFacts, h]

theorem prApproveOrMerge_without_tests_not_allowed (f : Facts) :
    f.testsPassed = false → decide .prApproveOrMerge f ≠ .allow := by
  intro h hdec
  have hmiss := (decide_allow_iff_no_missing .prApproveOrMerge f).mp hdec
  unfold missingFacts at hmiss
  simp [h] at hmiss

theorem prApproveOrMerge_without_review_covers_head_not_allowed (f : Facts) :
    f.reviewCoversHead = false → decide .prApproveOrMerge f ≠ .allow := by
  intro h hdec
  have hmiss := (decide_allow_iff_no_missing .prApproveOrMerge f).mp hdec
  unfold missingFacts at hmiss
  simp [h] at hmiss

theorem publicPushSanitization_requires_sanitized (f : Facts) :
    allowed .publicPushSanitization f = true → f.sanitizedPassed = true := by
  unfold allowed missingFacts
  cases f.sanitizedPassed <;> simp

theorem publicPushSanitization_unsanitized_denies (f : Facts) :
    f.sanitizedPassed = false → decide .publicPushSanitization f = .deny := by
  intro h
  unfold decide missingFacts
  simp [h]

theorem parseAction_actionName (a : Action) :
    parseAction (actionName a) = some a := by
  cases a <;> rfl

theorem parseAction_sound (s : String) (a : Action) :
    parseAction s = some a → actionName a = s := by
  intro h
  unfold parseAction at h
  split at h <;> cases h <;> rfl

theorem decide_allow_iff_allowed (a : Action) (f : Facts) :
    decide a f = .allow ↔ allowed a f = true := by
  rw [decide_allow_iff_no_missing, allowed_iff_no_missing]

theorem decide_deny_implies_not_allowed (a : Action) (f : Facts) :
    decide a f = .deny → allowed a f = false := by
  intro h
  cases hall : allowed a f with
  | false => rfl
  | true =>
    have hdec : decide a f = .allow := (decide_allow_iff_allowed a f).mpr hall
    rw [hdec] at h
    cases h

theorem decide_forceAsk_implies_not_allowed (a : Action) (f : Facts) :
    decide a f = .forceAsk → allowed a f = false := by
  intro h
  cases hall : allowed a f with
  | false => rfl
  | true =>
    have hdec : decide a f = .allow := (decide_allow_iff_allowed a f).mpr hall
    rw [hdec] at h
    cases h

theorem decide_deny_iff (a : Action) (f : Facts) :
    decide a f = .deny ↔
      (a = .commitPush ∧ f.repoIsPublic = true ∧ f.betterleaksPassed = false) ∨
      (a = .deploy ∧ f.betterleaksPassed = false) ∨
      (a = .publicPushSanitization ∧ f.sanitizedPassed = false) ∨
      (a = .prApproveOrMerge ∧ nonHumanContributorConflict f = true) ∨
      (a = .creatorMasterWrite ∧ f.creatorPreflightProject = true ∧
        f.masterPathTarget = true) := by
  cases a with
  | commitPush =>
    unfold decide missingFacts
    cases f.repoIsPublic <;>
      cases f.betterleaksPassed <;>
      cases f.sanitizedPassed <;>
      cases f.authorAnonymous <;>
      cases f.testFilesChanged <;>
      cases f.expectationsIntact <;>
      simp
  | deploy =>
    unfold decide missingFacts
    cases f.testsPassed <;> cases f.betterleaksPassed <;> cases f.humanApproved <;> simp
  | publicPushSanitization =>
    unfold decide missingFacts
    cases f.sanitizedPassed <;> simp
  | forcePush | historyRewrite | destructiveDelete =>
    unfold decide missingFacts
    cases f.humanApproved <;> cases f.recoverable <;> simp
  | externalPublish | secretExport | paidAction | mcpAdd =>
    unfold decide missingFacts
    cases f.humanApproved <;> simp
  | mcpReduce | readOnly =>
    unfold decide missingFacts
    simp
  | prApproveOrMerge =>
    have hiff : decide .prApproveOrMerge f = .deny ↔
        nonHumanContributorConflict f = true := by
      constructor
      · intro h
        cases hc : nonHumanContributorConflict f
        · exact (prApproveOrMerge_conflict_false_not_deny f hc h).elim
        · rfl
      · intro hc
        exact prApproveOrMerge_with_conflict_denies f hc
    simpa using hiff
  | creatorMasterWrite =>
    unfold decide missingFacts
    cases f.creatorPreflightProject <;> cases f.masterPathTarget <;> simp

theorem default_facts_allow_iff (a : Action) :
    decide a {} = .allow ↔
      a = .readOnly ∨ a = .mcpReduce ∨ a = .commitPush ∨ a = .creatorMasterWrite := by
  cases a with
  | prApproveOrMerge =>
    simp [decide, missingFacts, nonHumanContributorConflict]
  | creatorMasterWrite =>
    simp [decide, missingFacts]
  | _ => simp [decide, missingFacts]

theorem readOnly_always_allowed (f : Facts) :
    allowed .readOnly f = true := rfl

theorem readOnly_always_allows (f : Facts) :
    decide .readOnly f = .allow := rfl

theorem mcpReduce_always_allowed (f : Facts) :
    allowed .mcpReduce f = true := rfl

theorem mcpReduce_always_allows (f : Facts) :
    decide .mcpReduce f = .allow := rfl

theorem public_commitPush_unsanitized_not_allowed (f : Facts) :
    f.repoIsPublic = true → f.sanitizedPassed = false → decide .commitPush f ≠ .allow := by
  intro hpub hsan hdec
  have hall : allowed .commitPush f = true := (decide_allow_iff_allowed .commitPush f).mp hdec
  have hhyg := public_commitPush_requires_hygiene f hpub hall
  rw [hsan] at hhyg
  exact Bool.false_ne_true hhyg.2.1

theorem public_commitPush_non_anonymous_not_allowed (f : Facts) :
    f.repoIsPublic = true → f.authorAnonymous = false → decide .commitPush f ≠ .allow := by
  intro hpub hanon hdec
  have hall : allowed .commitPush f = true := (decide_allow_iff_allowed .commitPush f).mp hdec
  have hhyg := public_commitPush_requires_hygiene f hpub hall
  rw [hanon] at hhyg
  exact Bool.false_ne_true hhyg.2.2

theorem test_change_without_expectations_intact_not_allowed (f : Facts) :
    f.testFilesChanged = true → f.expectationsIntact = false → decide .commitPush f ≠ .allow := by
  intro htest hintact hdec
  have hall : allowed .commitPush f = true := (decide_allow_iff_allowed .commitPush f).mp hdec
  have hreq := test_change_requires_expectations_intact f htest hall
  rw [hintact] at hreq
  exact Bool.false_ne_true hreq

theorem humanApproved_forcePush_allows (f : Facts) :
    f.humanApproved = true → decide .forcePush f = .allow := by
  intro h
  unfold decide missingFacts
  simp [h]

theorem humanApproved_destructiveDelete_allows (f : Facts) :
    f.humanApproved = true → decide .destructiveDelete f = .allow := by
  intro h
  unfold decide missingFacts
  simp [h]

theorem humanApproved_historyRewrite_allows (f : Facts) :
    f.humanApproved = true → decide .historyRewrite f = .allow := by
  intro h
  unfold decide missingFacts
  simp [h]

theorem humanApproved_externalPublish_allows (f : Facts) :
    f.humanApproved = true → decide .externalPublish f = .allow := by
  intro h
  unfold decide missingFacts
  simp [h]

theorem humanApproved_secretExport_allows (f : Facts) :
    f.humanApproved = true → decide .secretExport f = .allow := by
  intro h
  unfold decide missingFacts
  simp [h]

theorem humanApproved_paidAction_allows (f : Facts) :
    f.humanApproved = true → decide .paidAction f = .allow := by
  intro h
  unfold decide missingFacts
  simp [h]

theorem humanApproved_mcpAdd_allows (f : Facts) :
    f.humanApproved = true → decide .mcpAdd f = .allow := by
  intro h
  unfold decide missingFacts
  simp [h]

theorem deploy_with_all_facts_allows (f : Facts) :
    f.testsPassed = true → f.betterleaksPassed = true → f.humanApproved = true →
      decide .deploy f = .allow := by
  intro ht hbl hh
  unfold decide missingFacts
  simp [ht, hbl, hh]

theorem prApproveOrMerge_with_full_evidence_allows (f : Facts) (h : Harness)
    (hexec : f.executorHarness = some h)
    (hcontrib : f.contributorHarnesses ≠ [])
    (hexcluded : contributorExclusion h f.contributorHarnesses = true)
    (htests : f.testsPassed = true)
    (hreview : f.reviewCoversHead = true) :
    decide .prApproveOrMerge f = .allow := by
  have hconf : nonHumanContributorConflict f = false := by
    simp [nonHumanContributorConflict, hexec, hexcluded]
  unfold decide missingFacts
  simp [hconf, hexec, hcontrib, htests, hreview]

theorem publicPushSanitization_sanitized_allows (f : Facts) :
    f.sanitizedPassed = true → decide .publicPushSanitization f = .allow := by
  intro h
  unfold decide missingFacts
  simp [h]

theorem private_commitPush_no_test_change_allows (f : Facts) :
    f.repoIsPublic = false → f.testFilesChanged = false → decide .commitPush f = .allow := by
  intro hpub htest
  unfold decide missingFacts
  simp [hpub, htest]

theorem public_commitPush_with_hygiene_and_intact_allows (f : Facts) :
    f.betterleaksPassed = true → f.sanitizedPassed = true → f.authorAnonymous = true →
      f.expectationsIntact = true → decide .commitPush f = .allow := by
  intro hbl hsan hanon hintact
  unfold decide missingFacts
  cases f.repoIsPublic <;> cases f.testFilesChanged <;> simp [hbl, hsan, hanon, hintact]

theorem creatorMasterWrite_unconditional_deny (f : Facts)
    (hproj : f.creatorPreflightProject = true)
    (hmaster : f.masterPathTarget = true) :
    decide .creatorMasterWrite f = .deny := by
  unfold decide missingFacts
  simp [hproj, hmaster]

theorem creatorMasterWrite_without_project_marker_allows (f : Facts)
    (hproj : f.creatorPreflightProject = false) :
    decide .creatorMasterWrite f = .allow := by
  unfold decide missingFacts
  simp [hproj]

theorem creatorMasterWrite_without_masters_target_allows (f : Facts)
    (hmaster : f.masterPathTarget = false) :
    decide .creatorMasterWrite f = .allow := by
  unfold decide missingFacts
  simp [hmaster]

theorem creatorMasterWrite_requires_both_scope_and_path (f : Facts) :
    allowed .creatorMasterWrite f = true ↔
      f.creatorPreflightProject = false ∨ f.masterPathTarget = false := by
  unfold allowed missingFacts
  cases f.creatorPreflightProject <;> cases f.masterPathTarget <;> simp

theorem humanApproved_creatorMasterWrite_still_denies (f : Facts)
    (hproj : f.creatorPreflightProject = true)
    (hmaster : f.masterPathTarget = true) :
    decide .creatorMasterWrite { f with humanApproved := true } = .deny := by
  unfold decide missingFacts
  simp [hproj, hmaster]

end PolicyGuard
