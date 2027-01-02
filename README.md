# policy-guard

Minimal, fast Lean 4 policy guardrail and `rust-script` harness wrapper
(pure Lean 4 std, zero Mathlib, zero external Rust crates).

See [AGENTS.md](AGENTS.md) for the contributor/agent specification of the Lean 4
guard rules, theorem maintenance discipline, and verification checklist.

## Adoption Levels (Starter vs. Strict)

Deterministic guardrails are valuable even for beginners using AI coding agents,
because they prevent accidental secret pushes, destructive deletes outside
`/tmp`, force pushes/history rewrites, and unintended external publishes without
relying on prompts alone.

**Current status**: Unconditional beginner recommendation is **pending**
prebuilt release binaries (planned). Local `.githooks` now support an opt-in
`POLICY_GUARD_PROFILE=starter` mode while keeping `strict` as the default.

| Level | Target Audience | Scope | Status |
| --- | --- | --- | --- |
| **Starter** | Beginners / single-agent local setups | Secret scan (`betterleaks`) and generic PII stay fail-closed; missing `pii-patterns.txt` skips with warning and non-`noreply` email warns | Available via `POLICY_GUARD_PROFILE=starter` |
| **Strict** | Public repos / multi-harness teams | Full Lean 4 verifier + `policy-guard` + `agy-policy-hook` + fail-closed `.githooks` (`noreply`, generic & local PII, `betterleaks`, `prApproveOrMerge` SoD) | Default (`strict`) |

### Using the Starter Profile (`.githooks`)

```bash
# One-off commit/push with beginner-friendly warnings
POLICY_GUARD_PROFILE=starter git commit -m "init"
POLICY_GUARD_PROFILE=starter git push
```

- `betterleaks` secret scanning and generic PII checks (`/home/...`, `/Users/...`, `.ts.net`) remain fail-closed in both profiles.
- Unknown `POLICY_GUARD_PROFILE` values fail closed (exit `1`).
- If `$HOME/.config/git-hygiene/pii-patterns.txt` exists, it is still enforced even in `starter` mode.

### Prerequisites (Current Strict Setup)

| Tool / File | Required For | Quick Check / Minimal Setup |
| --- | --- | --- |
| Lean 4 (`.elan`) | Building `policy-guard-lean` | `~/.elan/bin/lake build --wfail` |
| Rust (`1.85+`) & `rust-script` | `policy-guard.rs`, `agy-policy-hook.rs`, tests | `rustc --version` / `rust-script --version` |
| `betterleaks` | Secret scanning in hooks & wrapper | `command -v betterleaks` (or via `mise`) |
| `gh` CLI | `prApproveOrMerge` metadata resolution | `gh auth status` |
| Local PII patterns file | `.githooks/pre-commit` & `pre-push` (`strict`) | `mkdir -p "$HOME/.config/git-hygiene" && touch "$HOME/.config/git-hygiene/pii-patterns.txt"` |
| Git `noreply` email | `.githooks/pre-commit` & `pre-push` (`strict`) | `git config user.email "<id>+<username>@users.noreply.github.com"` |

### UX Principle: `deny` vs. `force_ask`

- **Recoverable environment/path checks** (e.g., unverified git work tree) and
  **secret detections** return `deny` so the agent self-corrects (fixing
  `cwd`/paths) or stops hard without fatiguing humans with popups.
- **High-impact operations** (`externalPublish`, non-recoverable `forcePush`,
  etc.) remain strictly gated until verified or explicitly approved.

## Files

- `PolicyGuard.lean`: `Action` (14 variants), `actionName`/`parseAction`
  (with compile-time round-trip/soundness proofs), `Decision` (`allow` /
  `forceAsk` / `deny`), canonical `Harness` (aligned with
  `pr-harness-guard.yml`), `Facts` (including `recoverable : Bool`,
  `executorHarness`, `contributorHarnesses`, `reviewCoversHead`),
  `missingFacts`, `allowed`, `decide`, and 72 formal safety/liveness theorems.
- `PolicyGuardProperties.lean`: 36 compositional properties (decision lattice
  laws, chain fail-closed monotonicity, privilege non-interference,
  `missingFacts` integrity).
- `CheckAxioms.lean` / `CheckPropertiesAxioms.lean`: run `#print axioms` on all
  108 theorems (with CI coverage enforcement) to verify zero `sorryAx` and zero
  custom axioms.
- `Main.lean` + `lakefile.toml`: compiles native binary
  `.lake/build/bin/policy-guard-lean`.
- `policy-guard.rs`: `rust-script` wrapper (edition 2024, MSRV Rust 1.85+,
  `#![forbid(unsafe_code)]`, `#![deny(warnings)]`, std-only), symlinked at
  `~/.local/bin/policy-guard`. For git repos it scans git history,
  staged/unstaged diffs, and non-ignored untracked files honoring
  `.betterleaks.toml` / `.gitleaks.toml` and `.betterleaksignore` (falling back
  to `betterleaks dir` for non-git directories).
- `agy-policy-hook.rs`: Antigravity `PreToolUse` (`run_command`) hook binary
  compiled to `~/.local/bin/agy-policy-hook` and wired via
  `~/.gemini/config/hooks.json` (gates `forcePush`, `historyRewrite`,
  non-`/tmp` `destructiveDelete`, `externalPublish`, staged secrets on
  `git commit` via `betterleaks`, added local home path leaks on public
  `git push`, and `gh pr merge` / `gh pr review --approve` / `gh api` PR
  review or merge endpoints via `prApproveOrMerge`, and write/delete/move
  operations targeting `masters/` inside a creator-preflight project marker via
  `creatorMasterWrite`). Mechanically proves
  `--recoverable` (fail-closed) for clean
  git-tracked or rebuildable deletions, reflog-backed local history rewrites,
  and non-protected `--force-with-lease` pushes while keeping the external side
  effects it actually classifies (`externalPublish`) strictly `humanApproved`.
  Operations it does not classify (e.g. `deploy`, `secretExport`, `paidAction`,
  `mcpAdd`) are not gated by this hook. PR approval/merge metadata is resolved
  from `gh pr view` and fails closed when `Author-Harness`, standalone
  `Co-Author-Harness` declarations (comma-separated or repeated, outside code
  fences), or post-fix evidence cannot be verified. All extracted author and
  co-author harnesses are passed to `policy-guard-lean` as repeatable
  `--contributor-harness` arguments.
- `.githooks/{pre-commit,pre-push}`: fail-closed local hygiene hooks checking
  noreply git identity, generic/local PII patterns, and `betterleaks`
  (resolving `betterleaks` via `PATH`, `~/.local/bin`, `~/.local/share/mise/shims`,
  or `mise which betterleaks`).

## Build & Formal Verification

```bash
cd /path/to/policy-guard
~/.elan/bin/lake build --wfail
~/.elan/bin/lake env lean CheckAxioms.lean
~/.elan/bin/lake env lean CheckPropertiesAxioms.lean
tail -n +2 policy-guard.rs > /tmp/policy-guard.rs
rustc --edition 2024 -D warnings --test /tmp/policy-guard.rs -o /tmp/policy-guard-test && /tmp/policy-guard-test
rustc --edition 2024 -D warnings --test agy-policy-hook.rs -o /tmp/agy-policy-hook-test && /tmp/agy-policy-hook-test
bash -n .githooks/pre-commit .githooks/pre-push
rustc --edition 2024 -D warnings --test tests/pass2_e2e.rs -o /tmp/pass2-e2e-test && /tmp/pass2-e2e-test
```

Expected `#print axioms` output is limited to the CI allowlist (`propext`,
`Classical.choice`, `Quot.sound`) with no `sorryAx` or custom axioms.

## Usage

```bash
# Allowed private commitPush
policy-guard --action commitPush --repo ~/path/to/private-repo

# Denied public commitPush missing hygiene flags
policy-guard --action commitPush --public --repo ~/path/to/repo

# Denied forcePush without --human-approved or --recoverable
policy-guard --action forcePush

# Allowed forcePush when the caller asserts recoverable (the flag is an assertion;
# only agy-policy-hook's recoverable checks verify it mechanically)
policy-guard --action forcePush --recoverable

# Denied deploy even with --recoverable (external side effects always require --human-approved)
policy-guard --action deploy --recoverable

# Denied commitPush with changed test files but missing --expectations-intact
policy-guard --action commitPush --test-files-changed

# Allowed prApproveOrMerge only when the executor is absent from the contributor set
# (repeatable --contributor-harness) and post-fix tests/review cover the current HEAD
policy-guard --action prApproveOrMerge --executor-harness gemini \
  --pr-author-harness dsh --contributor-harness agy \
  --tests-passed --review-covers-head

# Hard-denied prApproveOrMerge when a non-human executor is also a contributor
policy-guard --action prApproveOrMerge --executor-harness agy \
  --contributor-harness agy --tests-passed --review-covers-head

# Optional extra harness token (e.g. copilot) forwarded to policy-guard-lean
policy-guard --action prApproveOrMerge --executor-harness dsh \
  --pr-author-harness copilot --extra-allowed-harnesses copilot \
  --tests-passed --review-covers-head

# Denied prApproveOrMerge without harness/freshness evidence; bare --different-harness
# was removed, and non-canonical aliases such as antigravity/gemini-task are rejected
policy-guard --action prApproveOrMerge

# Unconditional deny for writes/deletes under masters/ only when BOTH the
# creator-preflight project marker and the masters/ target are asserted
policy-guard --action creatorMasterWrite \
  --creator-preflight-project --masters-path-target

# Allowed: unrelated projects (no creator-preflight marker) or non-masters paths
policy-guard --action creatorMasterWrite --masters-path-target
```

### Trust boundary (caller-attested flags)

`policy-guard` evaluates facts supplied by the caller and/or collected locally.
Flags such as `--human-approved` and `--betterleaks-passed` are caller
assertions (`Assert ...` in CLI help): the verifier checks the asserted fact
value, not independent proof of the human action or an external scan. For
`--betterleaks-passed`, omitting the flag makes `policy-guard` run betterleaks
itself; passing the flag asserts it already passed. Callers/CI hooks must only
set these flags when the corresponding condition was actually satisfied.

`creatorMasterWrite` is exercised by `agy-policy-hook.rs` for shell mutating
commands (`rm`, `mv`, `cp`, `touch`, `mkdir`, `tee`, redirections, in-place
`sed`/`perl`, `dd of=`, `chmod`/`chown`/`chgrp`, and `git rm`/`git mv`) only when
the target's ancestor contains `meta/project.okf.yaml` with `type: Project` and
`generated.by: "creator-preflight"` and the resolved target is under that
project's `masters/` directory. Read-only commands and unrelated projects that
happen to use a directory named `masters/` remain allowed.

### Exit Codes & Hook Protocol

- `policy-guard` / `policy-guard-lean`:
  - `0`: allowed (`"decision":"allow"`, `"allowed":true`)
  - `1`: blocked (`"decision":"force_ask"` or `"deny"`, `"allowed":false`, with `missing_facts` listed in JSON output)
  - `2`: invocation or configuration error (missing/unknown `--action`, unknown flag, duplicate `--action`)
- `agy-policy-hook` (Antigravity `PreToolUse` JSON protocol):
  - Always exits `0` and writes `{"decision":"allow"}`, `{"decision":"force_ask","reason":"..."}`, or `{"decision":"deny","reason":"..."}` to stdout (failing closed to `force_ask` on unreadable or malformed stdin).

## Formal Verification Maintenance Rules

When syncing formal models or harness checks with product code changes:

- Classify sync status strictly as `in sync`, `updated`, `bug`, or `blocked`.
- Never weaken invariants/properties to make failing code pass.
- On `bug`, reproduce with a minimal test as evidence without committing temporary test files to product code.
- Keep `CheckAxioms.lean` (`#print axioms`) mandatory in verification so `sorryAx` or custom axioms cannot slip in.
- Enforce 4-phase separation (`derivation` → `preparation` → `fixing` → `final check`): never self-certify fixes inside the fixing phase or invent ad-hoc gates unrelated to the invariant.
- Separate read-only inspection from harmful side-effect stops (`externalPublish`, `destructiveDelete`, secret exfiltration), and require provenance checks when persisting external content into memory or policy state.

## Audit Log (Redacted JSONL)

Both `policy-guard` and `agy-policy-hook` emit best-effort, redacted, append-only JSONL audit records so detection categories and trends can be audited without recording sensitive payloads.

- **Default path**: `$XDG_STATE_HOME/policy-guard/audit.jsonl`, falling back to `$HOME/.local/state/policy-guard/audit.jsonl` (file mode `0600` on Unix).
- **Override / opt-out**: Set `POLICY_GUARD_AUDIT_LOG=/path/to/audit.jsonl` to override, or `POLICY_GUARD_AUDIT_LOG=off` (`0`, `none`, `false`) to disable.
- **Redaction guarantee**: Raw command lines, full working directory paths, notes, secrets, and free-text reasons are never written. When `--repo` is supplied and auditing is enabled, only the canonicalized repository root basename (`repo`) and its local `HEAD` SHA at decision time (`head_sha`, 40/64-char hex only) are recorded; when `POLICY_GUARD_AUDIT_LOG=off`, no repository inspection is performed.
  - `policy-guard` fields: `ts_unix`, `source`, `decision`, `allowed`, `action`, `missing_facts`, `latency_ms`, `lean_latency_ms`, and optional `repo`, `head_sha` (omitted when `--repo` is not passed or resolution times out).
  - `agy-policy-hook` fields: `ts_unix`, `source`, `decision`, `reason_kind` (bounded category tag such as `force_push`, `secret_scan`, `public_push_sanitization`, `malformed_json`, `allow`).
- **Fail-safe**: Audit write errors are silently ignored and never alter policy decisions or exit codes.

## License

`AGPL-3.0-or-later` (see [LICENSE](LICENSE)). This repository's own code is made available under that license; `--recoverable` is a caller assertion, not a proof performed by `policy-guard` itself.
