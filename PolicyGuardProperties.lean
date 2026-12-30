import PolicyGuard

namespace PolicyGuard.Properties

open PolicyGuard

/-- Numeric severity rank for decisions: `allow < forceAsk < deny`. -/
def decisionSeverity : Decision → Nat
  | .allow => 0
  | .forceAsk => 1
  | .deny => 2

/-- Fail-closed join of two decisions (most restrictive decision wins). -/
def mergeDecision : Decision → Decision → Decision
  | .deny, _ => .deny
  | _, .deny => .deny
  | .forceAsk, _ => .forceAsk
  | _, .forceAsk => .forceAsk
  | .allow, .allow => .allow

/-- Fail-closed evaluation of a compound action chain (e.g. shell pipe/chain). -/
def decideChain (actions : List Action) (f : Facts) : Decision :=
  actions.foldl (fun acc a => mergeDecision acc (decide a f)) .allow

/-- Monotone partial order on safety-evidence facts with fixed risk triggers. -/
def EvidenceLe (f1 f2 : Facts) : Prop :=
  f1.repoIsPublic = f2.repoIsPublic ∧
  f1.testFilesChanged = f2.testFilesChanged ∧
  (f1.betterleaksPassed = true → f2.betterleaksPassed = true) ∧
  (f1.sanitizedPassed = true → f2.sanitizedPassed = true) ∧
  (f1.authorAnonymous = true → f2.authorAnonymous = true) ∧
  (f1.testsPassed = true → f2.testsPassed = true) ∧
  (f1.expectationsIntact = true → f2.expectationsIntact = true) ∧
  (f1.humanApproved = true → f2.humanApproved = true) ∧
  (f1.recoverable = true → f2.recoverable = true) ∧
  f1.executorHarness = f2.executorHarness ∧
  f1.contributorHarnesses = f2.contributorHarnesses ∧
  (f1.reviewCoversHead = true → f2.reviewCoversHead = true) ∧
  f1.creatorPreflightProject = f2.creatorPreflightProject ∧
  f1.masterPathTarget = f2.masterPathTarget

/-- Monotone partial order on risk-trigger facts with fixed safety evidence. -/
def RiskLe (f1 f2 : Facts) : Prop :=
  (f1.repoIsPublic = true → f2.repoIsPublic = true) ∧
  (f1.testFilesChanged = true → f2.testFilesChanged = true) ∧
  f1.betterleaksPassed = f2.betterleaksPassed ∧
  f1.sanitizedPassed = f2.sanitizedPassed ∧
  f1.authorAnonymous = f2.authorAnonymous ∧
  f1.testsPassed = f2.testsPassed ∧
  f1.expectationsIntact = f2.expectationsIntact ∧
  f1.humanApproved = f2.humanApproved ∧
  f1.recoverable = f2.recoverable ∧
  f1.executorHarness = f2.executorHarness ∧
  f1.contributorHarnesses = f2.contributorHarnesses ∧
  f1.reviewCoversHead = f2.reviewCoversHead ∧
  f1.creatorPreflightProject = f2.creatorPreflightProject ∧
  (f1.masterPathTarget = true → f2.masterPathTarget = true)

/-- Canonical set of missing-fact names emitted by `missingFacts`. -/
def knownFactNames : List String :=
  [ "betterleaksPassed"
  , "sanitizedPassed"
  , "authorAnonymous"
  , "expectationsIntact"
  , "humanApproved"
  , "testsPassed"
  , "executorHarness"
  , "contributorHarnesses"
  , "contributorExclusion"
  , "reviewCoversHead"
  , "mastersReadOnly"
  ]

/-! ### 1. Decision Severity Lattice & Merge Laws -/

theorem mergeDecision_comm (d1 d2 : Decision) :
    mergeDecision d1 d2 = mergeDecision d2 d1 := by
  cases d1 <;> cases d2 <;> rfl

theorem mergeDecision_assoc (d1 d2 d3 : Decision) :
    mergeDecision (mergeDecision d1 d2) d3 = mergeDecision d1 (mergeDecision d2 d3) := by
  cases d1 <;> cases d2 <;> cases d3 <;> rfl

theorem mergeDecision_idem (d : Decision) :
    mergeDecision d d = d := by
  cases d <;> rfl

theorem mergeDecision_allow_left (d : Decision) :
    mergeDecision .allow d = d := by
  cases d <;> rfl

theorem mergeDecision_allow_right (d : Decision) :
    mergeDecision d .allow = d := by
  cases d <;> rfl

theorem mergeDecision_deny_left (d : Decision) :
    mergeDecision .deny d = .deny := by
  cases d <;> rfl

theorem mergeDecision_deny_right (d : Decision) :
    mergeDecision d .deny = .deny := by
  cases d <;> rfl

theorem mergeDecision_severity_eq_max (d1 d2 : Decision) :
    decisionSeverity (mergeDecision d1 d2) =
      max (decisionSeverity d1) (decisionSeverity d2) := by
  cases d1 <;> cases d2 <;> decide

theorem mergeDecision_severity_ge_left (d1 d2 : Decision) :
    decisionSeverity d1 ≤ decisionSeverity (mergeDecision d1 d2) := by
  cases d1 <;> cases d2 <;> decide

theorem mergeDecision_severity_ge_right (d1 d2 : Decision) :
    decisionSeverity d2 ≤ decisionSeverity (mergeDecision d1 d2) := by
  cases d1 <;> cases d2 <;> decide

theorem mergeDecision_allow_iff (d1 d2 : Decision) :
    mergeDecision d1 d2 = .allow ↔ d1 = .allow ∧ d2 = .allow := by
  cases d1 <;> cases d2 <;> simp [mergeDecision]

theorem mergeDecision_deny_iff (d1 d2 : Decision) :
    mergeDecision d1 d2 = .deny ↔ d1 = .deny ∨ d2 = .deny := by
  cases d1 <;> cases d2 <;> simp [mergeDecision]

/-! ### 2. Compound Action Chain Fail-Closed Monotonicity -/

private theorem foldl_mergeDecision_shift (init : Decision) (xs : List Action) (f : Facts) :
    xs.foldl (fun acc a => mergeDecision acc (decide a f)) init =
      mergeDecision init (decideChain xs f) := by
  induction xs generalizing init with
  | nil =>
    simp [decideChain, mergeDecision_allow_right]
  | cons a rest ih =>
    simp only [decideChain, List.foldl_cons]
    rw [ih (mergeDecision init (decide a f))]
    rw [ih (mergeDecision .allow (decide a f))]
    rw [mergeDecision_allow_left, mergeDecision_assoc]

theorem decideChain_nil (f : Facts) :
    decideChain [] f = .allow := rfl

theorem decideChain_singleton (a : Action) (f : Facts) :
    decideChain [a] f = decide a f := by
  simp [decideChain, mergeDecision_allow_left]

theorem decideChain_cons (a : Action) (rest : List Action) (f : Facts) :
    decideChain (a :: rest) f = mergeDecision (decide a f) (decideChain rest f) := by
  simp only [decideChain, List.foldl_cons, mergeDecision_allow_left]
  exact foldl_mergeDecision_shift (decide a f) rest f

theorem decideChain_append (xs ys : List Action) (f : Facts) :
    decideChain (xs ++ ys) f = mergeDecision (decideChain xs f) (decideChain ys f) := by
  induction xs with
  | nil =>
    simp [decideChain_nil, mergeDecision_allow_left]
  | cons a rest ih =>
    simp only [List.cons_append, decideChain_cons, ih, mergeDecision_assoc]

theorem decideChain_monotone_append_right (xs ys : List Action) (f : Facts) :
    decisionSeverity (decideChain xs f) ≤ decisionSeverity (decideChain (xs ++ ys) f) := by
  rw [decideChain_append]
  exact mergeDecision_severity_ge_left _ _

theorem decideChain_monotone_append_left (xs ys : List Action) (f : Facts) :
    decisionSeverity (decideChain ys f) ≤ decisionSeverity (decideChain (xs ++ ys) f) := by
  rw [decideChain_append]
  exact mergeDecision_severity_ge_right _ _

theorem decideChain_deny_if_mem_deny (actions : List Action) (f : Facts) (a : Action)
    (hmem : a ∈ actions) (hdeny : decide a f = .deny) :
    decideChain actions f = .deny := by
  induction actions with
  | nil => cases hmem
  | cons x rest ih =>
    rw [decideChain_cons]
    cases hmem with
    | head =>
      rw [hdeny, mergeDecision_deny_left]
    | tail _ htail =>
      rw [ih htail, mergeDecision_deny_right]

theorem decideChain_allow_iff_all_allow (actions : List Action) (f : Facts) :
    decideChain actions f = .allow ↔ ∀ a ∈ actions, decide a f = .allow := by
  induction actions with
  | nil =>
    simp [decideChain_nil]
  | cons x rest ih =>
    rw [decideChain_cons, mergeDecision_allow_iff, ih]
    constructor
    · intro ⟨hx, hrest⟩ a hmem
      cases hmem with
      | head => exact hx
      | tail _ htail => exact hrest a htail
    · intro hall
      exact ⟨hall x (List.Mem.head _), fun a htail => hall a (List.Mem.tail _ htail)⟩

theorem decideChain_not_allow_if_mem_missing (actions : List Action) (f : Facts) (a : Action)
    (hmem : a ∈ actions) (hmiss : missingFacts a f ≠ []) :
    decideChain actions f ≠ .allow := by
  intro hallow
  have ha := (decideChain_allow_iff_all_allow actions f).mp hallow a hmem
  exact hmiss ((decide_allow_iff_no_missing a f).mp ha)

/-! ### 3. Fact Monotonicity (Evidence Strengthening vs Risk Escalation) -/

theorem evidence_monotone_allowed (a : Action) (f1 f2 : Facts)
    (hle : EvidenceLe f1 f2) (hallow : allowed a f1 = true) :
    allowed a f2 = true := by
  rcases hle with ⟨hp, htf, hb, hs, hau, ht, he, hhu, hr, hexec, hcontrib, hrev,
    hproj, hmaster⟩
  cases a with
  | commitPush =>
    unfold allowed missingFacts at hallow ⊢
    rw [← hp, ← htf]
    cases hp1 : f1.repoIsPublic <;> cases htf1 : f1.testFilesChanged <;>
      cases hb1 : f1.betterleaksPassed <;> cases hs1 : f1.sanitizedPassed <;>
      cases hau1 : f1.authorAnonymous <;> cases he1 : f1.expectationsIntact <;>
      simp_all
  | forcePush | historyRewrite | destructiveDelete =>
    unfold allowed missingFacts at hallow ⊢
    cases hhu1 : f1.humanApproved <;> cases hr1 : f1.recoverable <;> simp_all
  | externalPublish | secretExport | paidAction | mcpAdd =>
    unfold allowed missingFacts at hallow ⊢
    cases hhu1 : f1.humanApproved <;> simp_all
  | deploy =>
    unfold allowed missingFacts at hallow ⊢
    cases ht1 : f1.testsPassed <;> cases hb1 : f1.betterleaksPassed <;>
      cases hhu1 : f1.humanApproved <;> simp_all
  | mcpReduce | readOnly =>
    rfl
  | prApproveOrMerge =>
    have ht2 := ht (prApproveOrMerge_requires_tests_passed f1 hallow)
    have hrev2 := hrev (prApproveOrMerge_requires_review_covers_head f1 hallow)
    have hconf1 := prApproveOrMerge_requires_contributor_exclusion f1 hallow
    have hmiss1 := (allowed_iff_no_missing .prApproveOrMerge f1).mp hallow
    have hexists : ∃ h, f1.executorHarness = some h := by
      cases hx : f1.executorHarness with
      | none => simp [missingFacts, hx] at hmiss1
      | some h => exact ⟨h, rfl⟩
    obtain ⟨h, hx1⟩ := hexists
    have hnonempty1 : f1.contributorHarnesses ≠ [] := by
      intro hempty
      simp [missingFacts, hx1, hempty] at hmiss1
    have hx2 : f2.executorHarness = some h := by rw [← hexec]; exact hx1
    have hnonempty2 : f2.contributorHarnesses ≠ [] := by
      rw [← hcontrib]; exact hnonempty1
    have hconf2 : nonHumanContributorConflict f2 = false := by
      unfold nonHumanContributorConflict at hconf1 ⊢
      rw [hx1] at hconf1
      rw [hx2]
      rw [← hcontrib]
      exact hconf1
    apply (allowed_iff_no_missing .prApproveOrMerge f2).mpr
    simp [missingFacts, hx2, hnonempty2, hconf2, ht2, hrev2]
  | publicPushSanitization =>
    unfold allowed missingFacts at hallow ⊢
    cases hs1 : f1.sanitizedPassed <;> simp_all
  | creatorMasterWrite =>
    unfold allowed missingFacts at hallow ⊢
    rw [← hproj, ← hmaster]
    exact hallow

theorem evidence_antitone_severity (a : Action) (f1 f2 : Facts)
    (hle : EvidenceLe f1 f2) :
    decisionSeverity (decide a f2) ≤ decisionSeverity (decide a f1) := by
  have hle_orig : EvidenceLe f1 f2 := hle
  rcases hle with ⟨hp, htf, hb, hs, hau, ht, he, hhu, hr, hexec, hcontrib, hrev,
    hproj, hmaster⟩
  cases a with
  | commitPush =>
    unfold decide missingFacts
    rw [← hp, ← htf]
    cases hp1 : f1.repoIsPublic <;> cases htf1 : f1.testFilesChanged <;>
      cases hb1 : f1.betterleaksPassed <;> cases hb2 : f2.betterleaksPassed <;>
      cases hs1 : f1.sanitizedPassed <;> cases hs2 : f2.sanitizedPassed <;>
      cases hau1 : f1.authorAnonymous <;> cases hau2 : f2.authorAnonymous <;>
      cases he1 : f1.expectationsIntact <;> cases he2 : f2.expectationsIntact <;>
      simp_all [decisionSeverity]
  | forcePush | historyRewrite | destructiveDelete =>
    unfold decide missingFacts
    cases hhu1 : f1.humanApproved <;> cases hhu2 : f2.humanApproved <;>
      cases hr1 : f1.recoverable <;> cases hr2 : f2.recoverable <;>
      simp_all [decisionSeverity]
  | externalPublish | secretExport | paidAction | mcpAdd =>
    unfold decide missingFacts
    cases hhu1 : f1.humanApproved <;> cases hhu2 : f2.humanApproved <;>
      simp_all [decisionSeverity]
  | deploy =>
    unfold decide missingFacts
    cases ht1 : f1.testsPassed <;> cases ht2 : f2.testsPassed <;>
      cases hb1 : f1.betterleaksPassed <;> cases hb2 : f2.betterleaksPassed <;>
      cases hhu1 : f1.humanApproved <;> cases hhu2 : f2.humanApproved <;>
      simp_all [decisionSeverity]
  | mcpReduce | readOnly =>
    simp [decide, missingFacts, decisionSeverity]
  | prApproveOrMerge =>
    have hconfEq : nonHumanContributorConflict f2 = nonHumanContributorConflict f1 := by
      unfold nonHumanContributorConflict contributorExclusion
      rw [← hexec, ← hcontrib]
    cases hc : nonHumanContributorConflict f1
    · have hc2 : nonHumanContributorConflict f2 = false := by rw [hconfEq, hc]
      have hne1 := prApproveOrMerge_conflict_false_not_deny f1 hc
      have hne2 := prApproveOrMerge_conflict_false_not_deny f2 hc2
      by_cases hall : allowed .prApproveOrMerge f1 = true
      · have hall2 := evidence_monotone_allowed .prApproveOrMerge f1 f2 hle_orig hall
        have hd1 := (decide_allow_iff_allowed .prApproveOrMerge f1).mpr hall
        have hd2 := (decide_allow_iff_allowed .prApproveOrMerge f2).mpr hall2
        simp [hd1, hd2, decisionSeverity]
      · have hd1 : decide .prApproveOrMerge f1 = .forceAsk := by
          cases h : decide .prApproveOrMerge f1 with
          | allow => exact (hall ((decide_allow_iff_allowed _ _).mp h)).elim
          | forceAsk => rfl
          | deny => exact (hne1 h).elim
        cases h2 : decide .prApproveOrMerge f2 with
        | allow => simp [decisionSeverity, hd1]
        | forceAsk => simp [decisionSeverity, hd1]
        | deny => exact (hne2 h2).elim
    · have hc2 : nonHumanContributorConflict f2 = true := by rw [hconfEq, hc]
      simp [prApproveOrMerge_with_conflict_denies f1 hc,
        prApproveOrMerge_with_conflict_denies f2 hc2, decisionSeverity]
  | publicPushSanitization =>
    unfold decide missingFacts
    cases hs1 : f1.sanitizedPassed <;> cases hs2 : f2.sanitizedPassed <;>
      simp_all [decisionSeverity]
  | creatorMasterWrite =>
    unfold decide missingFacts
    rw [← hproj, ← hmaster]
    exact Nat.le_refl _

theorem risk_antitone_allowed (a : Action) (f1 f2 : Facts)
    (hle : RiskLe f1 f2) (hallow : allowed a f2 = true) :
    allowed a f1 = true := by
  rcases hle with ⟨hp, htf, hb, hs, hau, ht, he, hhu, hr, hexec, hcontrib, hrev,
    hproj, hmaster⟩
  cases a with
  | commitPush =>
    unfold allowed missingFacts at hallow ⊢
    rw [hb, hs, hau, he]
    cases hp1 : f1.repoIsPublic <;> cases hp2 : f2.repoIsPublic <;>
      cases htf1 : f1.testFilesChanged <;> cases htf2 : f2.testFilesChanged <;>
      cases hb2 : f2.betterleaksPassed <;> cases hs2 : f2.sanitizedPassed <;>
      cases hau2 : f2.authorAnonymous <;> cases he2 : f2.expectationsIntact <;>
      simp_all
  | forcePush | historyRewrite | destructiveDelete =>
    unfold allowed missingFacts at hallow ⊢
    rw [hhu, hr]
    exact hallow
  | externalPublish | secretExport | paidAction | mcpAdd =>
    unfold allowed missingFacts at hallow ⊢
    rw [hhu]
    exact hallow
  | deploy =>
    unfold allowed missingFacts at hallow ⊢
    rw [ht, hb, hhu]
    exact hallow
  | mcpReduce | readOnly =>
    rfl
  | prApproveOrMerge =>
    unfold allowed missingFacts at hallow ⊢
    unfold nonHumanContributorConflict contributorExclusion
    rw [ht, hrev, hexec, hcontrib]
    exact hallow
  | publicPushSanitization =>
    unfold allowed missingFacts at hallow ⊢
    rw [hs]
    exact hallow
  | creatorMasterWrite =>
    unfold allowed missingFacts at hallow ⊢
    cases h1 : f1.creatorPreflightProject <;> cases h2 : f2.creatorPreflightProject <;>
      cases m1 : f1.masterPathTarget <;> cases m2 : f2.masterPathTarget <;>
      simp_all

theorem risk_monotone_severity (a : Action) (f1 f2 : Facts)
    (hle : RiskLe f1 f2) :
    decisionSeverity (decide a f1) ≤ decisionSeverity (decide a f2) := by
  rcases hle with ⟨hp, htf, hb, hs, hau, ht, he, hhu, hr, hexec, hcontrib, hrev,
    hproj, hmaster⟩
  cases a with
  | commitPush =>
    unfold decide missingFacts
    rw [hb, hs, hau, he]
    cases hp1 : f1.repoIsPublic <;> cases hp2 : f2.repoIsPublic <;>
      cases htf1 : f1.testFilesChanged <;> cases htf2 : f2.testFilesChanged <;>
      cases hb2 : f2.betterleaksPassed <;> cases hs2 : f2.sanitizedPassed <;>
      cases hau2 : f2.authorAnonymous <;> cases he2 : f2.expectationsIntact <;>
      simp_all [decisionSeverity]
  | forcePush | historyRewrite | destructiveDelete =>
    unfold decide missingFacts
    rw [hhu, hr]
    exact Nat.le_refl _
  | externalPublish | secretExport | paidAction | mcpAdd =>
    unfold decide missingFacts
    rw [hhu]
    exact Nat.le_refl _
  | deploy =>
    unfold decide missingFacts
    rw [ht, hb, hhu]
    exact Nat.le_refl _
  | mcpReduce | readOnly =>
    exact Nat.le_refl _
  | prApproveOrMerge =>
    unfold decide missingFacts
    unfold nonHumanContributorConflict contributorExclusion
    rw [ht, hrev, hexec, hcontrib]
    exact Nat.le_refl _
  | publicPushSanitization =>
    unfold decide missingFacts
    rw [hs]
    exact Nat.le_refl _
  | creatorMasterWrite =>
    unfold decide missingFacts
    cases h1 : f1.creatorPreflightProject <;> cases h2 : f2.creatorPreflightProject <;>
      cases m1 : f1.masterPathTarget <;> cases m2 : f2.masterPathTarget <;>
      simp_all [decisionSeverity]

/-! ### 4. Privilege Isolation & Non-Interference -/

theorem humanApproved_noninterference_public_betterleaks_deny (f : Facts)
    (hpub : f.repoIsPublic = true) (hbl : f.betterleaksPassed = false) (ha : Bool) :
    decide .commitPush { f with humanApproved := ha } = .deny := by
  unfold decide missingFacts
  simp [hpub, hbl]

theorem humanApproved_noninterference_deploy_betterleaks_deny (f : Facts)
    (hbl : f.betterleaksPassed = false) (ha : Bool) :
    decide .deploy { f with humanApproved := ha } = .deny := by
  unfold decide missingFacts
  cases f.testsPassed <;> simp [hbl]

theorem humanApproved_noninterference_sanitization_deny (f : Facts)
    (hs : f.sanitizedPassed = false) (ha : Bool) :
    decide .publicPushSanitization { f with humanApproved := ha } = .deny := by
  unfold decide missingFacts
  simp [hs]

theorem humanApproved_noninterference_prApproveOrMerge (f : Facts) (ha : Bool) :
    decide .prApproveOrMerge { f with humanApproved := ha } = decide .prApproveOrMerge f := by
  unfold decide missingFacts
  simp [nonHumanContributorConflict, contributorExclusion]

theorem humanApproved_noninterference_creatorMasterWrite (f : Facts) (ha : Bool) :
    decide .creatorMasterWrite { f with humanApproved := ha } =
      decide .creatorMasterWrite f := by
  unfold decide missingFacts
  cases f.creatorPreflightProject <;> cases f.masterPathTarget <;> simp

theorem recoverable_noninterference_strict_actions (a : Action) (f : Facts) (rec : Bool)
    (hstrict : a ≠ .forcePush ∧ a ≠ .historyRewrite ∧ a ≠ .destructiveDelete) :
    decide a { f with recoverable := rec } = decide a f := by
  cases a with
  | forcePush => exact absurd rfl hstrict.1
  | historyRewrite => exact absurd rfl hstrict.2.1
  | destructiveDelete => exact absurd rfl hstrict.2.2
  | commitPush | deploy | externalPublish | secretExport | paidAction
  | mcpAdd | mcpReduce | readOnly | prApproveOrMerge | publicPushSanitization
  | creatorMasterWrite =>
    rfl

/-! ### 5. Missing-Facts Integrity, Exhaustiveness & Equivalence Classes -/

theorem missingFacts_nodup (a : Action) (f : Facts) :
    (missingFacts a f).Nodup := by
  rcases f with ⟨pub, bl, san, anon, tst, tfc, exp, hum, rec, exec, contrib, rev,
    proj, master⟩
  cases a with
  | commitPush =>
    unfold missingFacts
    cases pub <;> cases bl <;> cases san <;> cases anon <;> cases tfc <;> cases exp <;>
      simp
  | deploy =>
    unfold missingFacts
    cases tst <;> cases bl <;> cases hum <;> simp
  | forcePush | historyRewrite | destructiveDelete =>
    unfold missingFacts
    cases hum <;> cases rec <;> simp
  | externalPublish | secretExport | paidAction | mcpAdd =>
    unfold missingFacts
    cases hum <;> simp
  | mcpReduce | readOnly =>
    simp [missingFacts]
  | prApproveOrMerge =>
    unfold missingFacts
    cases exec with
    | none =>
      by_cases hempty : contrib.isEmpty <;> cases tst <;> cases rev <;>
        simp [nonHumanContributorConflict, hempty]
    | some h =>
      by_cases hh : h = .human <;> by_cases hmem : h ∈ contrib <;>
        by_cases hempty : contrib.isEmpty <;> cases tst <;> cases rev <;>
        simp [nonHumanContributorConflict, contributorExclusion, hh, hmem, hempty]
  | publicPushSanitization =>
    unfold missingFacts
    cases san <;> simp
  | creatorMasterWrite =>
    unfold missingFacts
    cases proj <;> cases master <;> simp

theorem missingFacts_mem_knownFactNames (a : Action) (f : Facts) (m : String)
    (hm : m ∈ missingFacts a f) :
    m ∈ knownFactNames := by
  rcases f with ⟨pub, bl, san, anon, tst, tfc, exp, hum, rec, exec, contrib, rev,
    proj, master⟩
  cases a with
  | commitPush =>
    unfold missingFacts at hm
    cases pub <;> cases bl <;> cases san <;> cases anon <;> cases tfc <;> cases exp <;>
      (simp [knownFactNames] at hm ⊢;
        repeat (first | assumption | simp | (rcases hm with rfl | hm)))
  | deploy =>
    unfold missingFacts at hm
    cases tst <;> cases bl <;> cases hum <;>
      (simp [knownFactNames] at hm ⊢;
        repeat (first | assumption | simp | (rcases hm with rfl | hm)))
  | forcePush | historyRewrite | destructiveDelete =>
    unfold missingFacts at hm
    cases hum <;> cases rec <;>
      (simp [knownFactNames] at hm ⊢;
        repeat (first | assumption | simp | (rcases hm with rfl | hm)))
  | externalPublish | secretExport | paidAction | mcpAdd =>
    unfold missingFacts at hm
    cases hum <;>
      (simp [knownFactNames] at hm ⊢;
        repeat (first | assumption | simp | (rcases hm with rfl | hm)))
  | mcpReduce | readOnly =>
    simp [missingFacts] at hm
  | prApproveOrMerge =>
    unfold missingFacts at hm
    cases exec with
    | none =>
      by_cases hempty : contrib.isEmpty <;> cases tst <;> cases rev <;>
        (simp_all [knownFactNames, nonHumanContributorConflict];
          repeat (first | assumption | simp | (rcases hm with rfl | hm)))
    | some h =>
      cases hce : contributorExclusion h contrib <;>
        by_cases hempty : contrib.isEmpty <;> cases tst <;> cases rev <;>
        (simp_all [knownFactNames, nonHumanContributorConflict];
          repeat (first | assumption | simp | (rcases hm with rfl | hm)))
  | publicPushSanitization =>
    unfold missingFacts at hm
    cases san <;>
      (simp [knownFactNames] at hm ⊢;
        repeat (first | assumption | simp | (rcases hm with rfl | hm)))
  | creatorMasterWrite =>
    unfold missingFacts at hm
    cases proj <;> cases master <;>
      (simp [knownFactNames] at hm ⊢;
        repeat (first | assumption | simp | (rcases hm with rfl | hm)))

theorem hard_deny_only_on_declared_hard_deny_actions (a : Action) (f : Facts)
    (hdeny : decide a f = .deny) :
    a = .commitPush ∨ a = .deploy ∨ a = .publicPushSanitization ∨
      (a = .prApproveOrMerge ∧ nonHumanContributorConflict f = true) ∨
      (a = .creatorMasterWrite ∧ f.creatorPreflightProject = true ∧
        f.masterPathTarget = true) := by
  cases a with
  | commitPush => exact Or.inl rfl
  | deploy => exact Or.inr (Or.inl rfl)
  | publicPushSanitization => exact Or.inr (Or.inr (Or.inl rfl))
  | forcePush | historyRewrite | destructiveDelete =>
    unfold decide missingFacts at hdeny
    cases hh : f.humanApproved <;> cases hr : f.recoverable <;>
      simp [hh, hr] at hdeny
  | externalPublish | secretExport | paidAction | mcpAdd =>
    unfold decide missingFacts at hdeny
    cases hh : f.humanApproved <;> simp [hh] at hdeny
  | mcpReduce | readOnly =>
    simp [decide, missingFacts] at hdeny
  | prApproveOrMerge =>
    by_cases hc : nonHumanContributorConflict f = true
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hc⟩)))
    · have hcf : nonHumanContributorConflict f = false := by
        cases h : nonHumanContributorConflict f <;> simp_all
      exact (prApproveOrMerge_conflict_false_not_deny f hcf hdeny).elim
  | creatorMasterWrite =>
    unfold decide missingFacts at hdeny
    cases hp : f.creatorPreflightProject <;> cases hm : f.masterPathTarget <;>
      simp [hp, hm] at hdeny ⊢

theorem recoverable_actions_equiv (f : Facts) :
    decide .forcePush f = decide .destructiveDelete f ∧
    decide .destructiveDelete f = decide .historyRewrite f := by
  unfold decide missingFacts
  cases f.humanApproved <;> cases f.recoverable <;> simp

theorem human_only_actions_equiv (f : Facts) :
    decide .externalPublish f = decide .secretExport f ∧
    decide .secretExport f = decide .paidAction f ∧
    decide .paidAction f = decide .mcpAdd f := by
  unfold decide missingFacts
  cases f.humanApproved <;> simp

end PolicyGuard.Properties
