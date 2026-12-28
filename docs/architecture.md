# Policy Guard Architecture & Formal Verification Guide

`policy-guard` enforces high-risk action gates for AI coding agents by combining a formally
verified Lean 4 decision kernel with Rust runtime enforcement wrappers.

## Component Overview

| Component | Path | Role |
| --- | --- | --- |
| Formal Policy Kernel | [`PolicyGuard.lean`](../PolicyGuard.lean) | Defines `Action`, `Decision`, `Facts`, `missingFacts`, `allowed`, `decide`, and core safety theorems |
| Compositional Security Properties | [`PolicyGuardProperties.lean`](../PolicyGuardProperties.lean) | Proves decision lattice laws, compound chain fail-closed monotonicity, fact monotonicity, privilege non-interference, and `missingFacts` integrity |
| CLI Entrypoint | [`Main.lean`](../Main.lean) | Parses `--action` and boolean fact flags, emits JSON `{decision, allowed, missing_facts}` |
| Axiom Audit | [`CheckAxioms.lean`](../CheckAxioms.lean), [`CheckPropertiesAxioms.lean`](../CheckPropertiesAxioms.lean) | Verifies all theorems depend only on standard Lean axioms (no `sorryAx` or custom axioms) |
| CLI Wrapper | [`policy-guard.rs`](../policy-guard.rs) | Gathers local repo/git/hygiene facts and invokes the Lean kernel fail-closed |
| Agent Hook | [`agy-policy-hook.rs`](../agy-policy-hook.rs) | Inspects shell/tool invocations before execution and maps decisions to hook exit codes |
| Git Hooks | [`.githooks/`](../.githooks/) | Local `pre-commit` and `pre-push` PII/secret hygiene gates |

## Formal Decision Model (`PolicyGuard.lean`)

### Actions (13 variants)

`commitPush`, `forcePush`, `historyRewrite`, `deploy`, `externalPublish`, `destructiveDelete`,
`secretExport`, `paidAction`, `mcpAdd`, `mcpReduce`, `readOnly`, `prApproveOrMerge`,
`publicPushSanitization`.

### Decision Outcomes

| Decision | Meaning |
| --- | --- |
| `allow` | All required facts for the action are satisfied (`missing_facts` is empty) |
| `force_ask` | Action requires explicit human approval or missing soft preconditions |
| `deny` | Action violates a hard safety invariant (e.g. unsanitized public push or missing Betterleaks scan) |

### CLI Fact Flags (`Main.lean`)

- `--public`
- `--betterleaks-passed`
- `--sanitized-passed`
- `--author-anonymous`
- `--tests-passed`
- `--test-files-changed`
- `--expectations-intact`
- `--human-approved`
- `--executor-harness <canonical-name>`
- `--contributor-harness <canonical-name>` (repeatable)
- `--review-covers-head`
- `--recoverable`

Duplicate `--action` flags and unknown flags are rejected with a non-zero exit code.
Harness names use the canonical `dsh|agy|opencode|gemini|human|claude|bot` allowlist
from `pr-harness-guard.yml`; aliases and unknown names are rejected fail-closed.
`prApproveOrMerge` hard-denies a non-human executor that appears in the contributor
set, and requires post-fix `testsPassed` and `reviewCoversHead` evidence. Human
execution is the explicit break-glass exception for contributor exclusion.

## Fail-Closed Contract

1. **Kernel soundness**: `PolicyGuard.allowed_iff_no_missing` and
   `PolicyGuard.decide_allow_iff_no_missing` prove an action is allowed if and only if
   `missingFacts` is empty.
2. **Axiom hygiene**: `CheckAxioms.lean` and `CheckPropertiesAxioms.lean` print axioms for all
   67 kernel theorems and 35 compositional properties theorems; CI fails if any theorem
   introduces `sorryAx` or non-standard axioms.
3. **Runtime wrappers**: `policy-guard.rs` and `agy-policy-hook.rs` fail closed when inputs are
   unparseable, required scanners fail, or the Lean binary is unavailable.

## Verification Commands

```bash
# Lean 4 kernel & properties build & axiom checks
lake build --wfail
lake env lean CheckAxioms.lean
lake env lean CheckPropertiesAxioms.lean

# Rust wrapper, hook, and pass2 E2E unit tests
rustc --edition 2024 --test policy-guard.rs -o /tmp/policy-guard-test && /tmp/policy-guard-test
rustc --edition 2024 --test agy-policy-hook.rs -o /tmp/agy-policy-hook-test && /tmp/agy-policy-hook-test
rustc --edition 2024 -D warnings --test tests/pass2_e2e.rs -o /tmp/pass2-e2e-test && /tmp/pass2-e2e-test
```
