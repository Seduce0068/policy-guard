# policy-guard

Minimal, fast Lean 4 policy guardrail and `rust-script` harness wrapper
(pure Lean 4 std, zero Mathlib, zero external Rust crates).

## Files

- `PolicyGuard.lean`: `Action`, `Facts`, `missingFacts`, `allowed`, and 8 formal
  safety theorems.
- `CheckAxioms.lean`: runs `#print axioms` on all 8 theorems to verify zero
  `sorryAx` and zero custom axioms.
- `Main.lean` + `lakefile.toml`: compiles native binary
  `.lake/build/bin/policy-guard-lean`.
- `policy-guard.rs`: `rust-script` wrapper (edition 2024,
  `#![forbid(unsafe_code)]`, `#![deny(warnings)]`, std-only), symlinked at
  `~/.local/bin/policy-guard`. For git repos it scans git history,
  staged/unstaged diffs, and non-ignored untracked files honoring
  `.betterleaks.toml` / `.gitleaks.toml` and `.betterleaksignore` (falling back
  to `betterleaks dir` for non-git directories).
- `agy-policy-hook.rs`: Antigravity `PreToolUse` (`run_command`) hook binary
  compiled to `~/.local/bin/agy-policy-hook` and wired via
  `~/.gemini/config/hooks.json` (gates `forcePush`, `historyRewrite`,
  non-`/tmp` `destructiveDelete`, `externalPublish`, staged secrets on
  `git commit` via `betterleaks`, and added local home path leaks on public
  `git push`).

## Build & Formal Verification

```bash
cd ~/document/deepseek-harness/default-workspace/policy-guard
~/.elan/bin/lake build --wfail
~/.elan/bin/lake env lean CheckAxioms.lean
```

Expected `#print axioms` output uses standard Lean axioms only (`[propext]`)
with no `sorryAx` or custom axioms.

## Usage

```bash
# Allowed private commitPush
policy-guard --action commitPush --repo ~/path/to/private-repo

# Denied public commitPush missing hygiene flags
policy-guard --action commitPush --public --repo ~/path/to/repo

# Denied forcePush without --human-approved
policy-guard --action forcePush

# Denied commitPush with changed test files but missing --expectations-intact
policy-guard --action commitPush --test-files-changed

# Allowed prApproveOrMerge only when the executor harness differs from the PR author harness
policy-guard --action prApproveOrMerge --executor-harness dsh --pr-author-harness gemini

# Denied prApproveOrMerge when both harnesses are the same (agy == antigravity)
policy-guard --action prApproveOrMerge --executor-harness agy --pr-author-harness antigravity

# Denied prApproveOrMerge without any harness evidence (--different-harness also works as an explicit assertion)
policy-guard --action prApproveOrMerge
```

Exit codes:

- `0`: allowed
- `1`: denied (`missing_facts` listed in JSON output)
- `2`: invocation or configuration error

## Formal Verification Maintenance Rules

When syncing formal models or harness checks with product code changes:

- Classify sync status strictly as `in sync`, `updated`, `bug`, or `blocked`.
- Never weaken invariants/properties to make failing code pass.
- On `bug`, reproduce with a minimal test as evidence without committing temporary test files to product code.
- Keep `CheckAxioms.lean` (`#print axioms`) mandatory in verification so `sorryAx` or custom axioms cannot slip in.
- Enforce 4-phase separation (`derivation` → `preparation` → `fixing` → `final check`): never self-certify fixes inside the fixing phase or invent ad-hoc gates unrelated to the invariant.
- Separate read-only inspection from harmful side-effect stops (`externalPublish`, `destructiveDelete`, secret exfiltration), and require provenance checks when persisting external content into memory or policy state.
