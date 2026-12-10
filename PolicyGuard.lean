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
  | .externalPublish
  | .destructiveDelete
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

/-- An action is allowed iff no required facts are missing. -/
def allowed (a : Action) (f : Facts) : Bool :=
  (missingFacts a f).isEmpty

theorem allowed_iff_no_missing (a : Action) (f : Facts) :
    allowed a f = true ↔ missingFacts a f = [] := by
  unfold allowed
  cases h : missingFacts a f <;> simp

theorem forcePush_requires_human (f : Facts) :
    allowed .forcePush f = true → f.humanApproved = true := by
  unfold allowed missingFacts
  cases f.humanApproved <;> simp

theorem secretExport_requires_human (f : Facts) :
    allowed .secretExport f = true → f.humanApproved = true := by
  unfold allowed missingFacts
  cases f.humanApproved <;> simp

theorem paidAction_requires_human (f : Facts) :
    allowed .paidAction f = true → f.humanApproved = true := by
  unfold allowed missingFacts
  cases f.humanApproved <;> simp

theorem destructiveDelete_requires_human (f : Facts) :
    allowed .destructiveDelete f = true → f.humanApproved = true := by
  unfold allowed missingFacts
  cases f.humanApproved <;> simp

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

end PolicyGuard
