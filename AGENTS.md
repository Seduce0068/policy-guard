# AGENTS.md

Operational guide for contributors and AI agents working on `policy-guard`.

## Architecture & Source of Truth

- `PolicyGuard.lean` is the authoritative formal specification:
  - 14 `Action` variants: `commitPush`, `forcePush`, `historyRewrite`, `deploy`, `externalPublish`, `destructiveDelete`, `secretExport`, `paidAction`, `mcpAdd`, `mcpReduce`, `readOnly`, `prApproveOrMerge`, `publicPushSanitization`, `creatorMasterWrite`.
  - 3 `Decision` outcomes: `allow`, `forceAsk` (JSON: `force_ask`), `deny`.
  - `recoverable : Bool` only satisfies `forcePush`, `historyRewrite`, and `destructiveDelete`. External side effects (`deploy`, `externalPublish`, `secretExport`, `paidAction`, `mcpAdd`) ALWAYS require `humanApproved`.
  - Hard `deny` triggers when `missingFacts` is non-empty for:
    - `publicPushSanitization`
    - `commitPush` with `repoIsPublic = true` and `betterleaksPassed = false`
    - `deploy` with `betterleaksPassed = false`
    - `prApproveOrMerge` when a non-human `executorHarness` is in
      `contributorHarnesses` (`executorHarness = .human` is the explicit
      break-glass exception)
    - `creatorMasterWrite` when `creatorPreflightProject = true` and
      `masterPathTarget = true` (unconditional deny; `humanApproved` and
      `recoverable` do not bypass)
- `CheckAxioms.lean` and `CheckPropertiesAxioms.lean` verify all 72 kernel theorems and 36
  compositional properties theorems depend only on the Lean standard allowlist (`propext`,
  `Classical.choice`, `Quot.sound`) — zero `sorryAx`, zero custom axioms (CI enforces 100%
  coverage of every `theorem` in `PolicyGuard.lean` and `PolicyGuardProperties.lean`).
- `Main.lean` compiles to `.lake/build/bin/policy-guard-lean`:
  - Exit `0`: `allowed = true` (`"decision":"allow"`)
  - Exit `1`: `allowed = false` (`"decision":"force_ask"` or `"deny"`)
  - Exit `2`: invocation or argument error (fail-closed)
- `policy-guard.rs`: std-only Rust (`edition 2024`, `#![forbid(unsafe_code)]`, `#![deny(warnings)]`) CLI wrapper over `policy-guard-lean` with repository/hygiene inspection. Same exit codes (`0` / `1` / `2`).
- `agy-policy-hook.rs`: Antigravity `PreToolUse` (`run_command`) hook binary. Reads hook JSON on stdin, emits `{"decision":"allow"|"force_ask"|"deny",...}` on stdout, and exits `0` per hook protocol (failing closed to `force_ask` on malformed or unreadable stdin). It detects creator-preflight projects by requiring a real `meta/project.okf.yaml` with `type: Project` and `generated.by: "creator-preflight"` before hard-denying writes/deletes under that project's `masters/` directory, so unrelated projects using a generic `masters/` name are not blocked.

## Domain Glossary

| Concept | Canonical Symbol / Term | Forbidden Aliases / Synonyms | Source of Truth |
| --- | --- | --- | --- |
| Harness identifier | `dsh\|agy\|opencode\|gemini\|human\|claude\|bot` (+ optional non-alias `--extra-allowed-harnesses`) | `codex`, `antigravity`, `claude-code`, `deepseek`, `deepseek-harness`, `gemini-task` | `PolicyGuard.lean` / `Main.lean` |
| Policy verdict (Lean / JSON) | `allow`, `forceAsk` / `force_ask`, `deny` | `permit`, `ask`, `block`, `reject` | `PolicyGuard.lean` / `Main.lean` |
| Unsatisfied preconditions | `missingFacts` (JSON: `missing_facts`) | `violations`, `failed_checks`, `reasons` | `PolicyGuard.lean` / `Main.lean` |
| Local reversible override | `recoverable` (`--recoverable`) | `reversible`, `safe_retry`, `soft_delete` | `PolicyGuard.lean` / `Main.lean` |
| Human approval fact | `humanApproved` (`--human-approved`) | `approved`, `confirmed`, `user_ok` | `PolicyGuard.lean` / `Main.lean` |
| Cross-harness SoD inputs | `executorHarness`, `contributorHarnesses` | `reviewer_harness`, `author_harness`, `actor` | `PolicyGuard.lean` / `Main.lean` |
| Creator master write protection | `creatorMasterWrite`, `creatorPreflightProject`, `masterPathTarget`, `mastersReadOnly` | `masters_delete`, `write_block`, `protected_dir` | `PolicyGuard.lean` / `Main.lean` / `agy-policy-hook.rs` |

## Mandatory Verification Before Pushing

Run all applicable checks for the files you modified:

```bash
# 1. Lean 4 build & axiom gate (required whenever *.lean or lakefile.toml changes)
lake build --wfail
lake env lean CheckAxioms.lean
lake env lean CheckPropertiesAxioms.lean

# 2. Rust strict build & unit tests (required whenever *.rs changes)
tail -n +2 policy-guard.rs > /tmp/policy-guard.rs
rustc --edition 2024 -D warnings /tmp/policy-guard.rs -o /tmp/policy-guard
rustc --edition 2024 -D warnings --test /tmp/policy-guard.rs -o /tmp/policy-guard-test && /tmp/policy-guard-test
rustc --edition 2024 -D warnings agy-policy-hook.rs -o /tmp/agy-policy-hook
rustc --edition 2024 -D warnings --test agy-policy-hook.rs -o /tmp/agy-policy-hook-test && /tmp/agy-policy-hook-test

# 3. Git hook syntax check (required whenever .githooks/* changes)
bash -n .githooks/pre-commit .githooks/pre-push

# 4. Hook end-to-end tests (required whenever .githooks/* or tests/pass2_e2e.rs changes)
rustc --edition 2024 -D warnings --test tests/pass2_e2e.rs -o /tmp/pass2-e2e-test && /tmp/pass2-e2e-test
```

## Formal Verification Maintenance Discipline

- Never weaken Lean theorems, `missingFacts`, or `decide` invariants to make failing wrapper/hook code pass.
- Whenever a new `Action`, `Facts` field, or `Decision` rule is added to `PolicyGuard.lean`, add corresponding safety theorems AND register them in `CheckAxioms.lean`.
- Keep `.githooks/` fail-closed: `betterleaks` lookup checks `PATH`, `$HOME/.local/bin`, `$HOME/.local/share/mise/shims`, and `mise which betterleaks`, blocking commits/pushes if absent.
- Follow the 4-phase separation (`derivation` → `preparation` → `fixing` → `final check`) and cross-harness review (`Author-Harness: <harness>` in PR body; never self-merge).
