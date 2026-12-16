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
  deriving Repr, DecidableEq, Inhabited

/-- Unified enforcement decision derived from `(Action, Facts)`. -/
inductive Decision where
  | allow
  | forceAsk
  | deny
  deriving Repr, DecidableEq, Inhabited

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
  differentHarness : Bool := false
  recoverable : Bool := false
  deriving Repr, DecidableEq, Inhabited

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
    if f.differentHarness then [] else ["differentHarness"]
  | .publicPushSanitization =>
    if f.sanitizedPassed then [] else ["sanitizedPassed"]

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

theorem prApproveOrMerge_requires_different_harness (f : Facts) :
    allowed .prApproveOrMerge f = true → f.differentHarness = true := by
  unfold allowed missingFacts
  cases f.differentHarness <;> simp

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

theorem prApproveOrMerge_without_different_harness_not_allowed (f : Facts) :
    f.differentHarness = false → decide .prApproveOrMerge f ≠ .allow := by
  intro h
  unfold decide missingFacts
  simp [h]

theorem publicPushSanitization_requires_sanitized (f : Facts) :
    allowed .publicPushSanitization f = true → f.sanitizedPassed = true := by
  unfold allowed missingFacts
  cases f.sanitizedPassed <;> simp

theorem publicPushSanitization_unsanitized_denies (f : Facts) :
    f.sanitizedPassed = false → decide .publicPushSanitization f = .deny := by
  intro h
  unfold decide missingFacts
  simp [h]

end PolicyGuard
