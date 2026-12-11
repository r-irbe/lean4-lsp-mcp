# Isolated Lean environment repair SPEC

Status: isolated prototype implementation complete; independent review required, no adoption. A/B/C owning callers and scoped tests are implemented. MCP and pi-lens production builds pass; full pi-lens root typecheck and expanded suite are NOT green (see REVIEW.md for exact failures and qualified baseline evidence). The phased direction below was approved before source edits.

## Authority and immutable inputs

- Sole writer: this worker, sequentially across the two detached worktrees.
- MCP worktree: `/home/radu/code/sair-upstream-lab/2026-11-02-repairs/lean-lsp-mcp`, base `77c3844ca96f0f740729465c8ac39412b2edfced`.
- pi-lens worktree: sibling `pi-lens`, base `48a4240df5da9e3de4e74e4a1ce0d4d2ba7633dc`.
- Canonical checkouts are read-only. No staging, commits, pushing, installs, network, defaults or toolchain pins changed. Dependencies, if linked, are read-only inputs.
- Canonical MCP has an unrelated 101-line `src/index.ts` handbook patch. It does not intersect environment seams; do not inherit it. Its separately recorded binary-diff SHA-256 is `b8f7f93b9639647dcbb6aa71661e819e6a29bbc957b5ae9720870ac0a94f3cdd`.
- No secret-bearing config, process environment dumps, telemetry or .env files copied.

## Upfront seam partition

| Slice | Owner | Real callers | Scope / gate |
| --- | --- | --- | --- |
| A | MCP `src/project_root.ts` | top-level `main`, stdin planner, worker root resolver | Separate Lake root from nearest toolchain pin; typed trusted context only after admission decision; no implicit global LEAN_PATH |
| B | MCP `FileWorkerManager`, `LeanSysrootBridge` | goals/diagnostics/resync; `lean_ffi` and FFI inspection | Environment-sensitive session reuse; exact-context prefix lookup; late child exit cannot remove replacement |
| C1 | pi-lens `clients/lsp/config.ts`; unchanged server traits | existing registry -> registered Lean producer -> launchLSP | Preserve requiresProjectRoot, executesProjectCode, analyzer lock behavior, session ceilings and trust admission |
| C2 | pi-lens `cpp-check.ts` | dispatch fallback runner -> existing registered Lean override | No global includes. Admitted exact compiler prefix only. Genuine C errors remain findings. Minimal typed admission approved and implemented in the existing registry owner |

No giant refactor or cross-checkout runtime dependency. Not all scout proposals must ship. A registration-only descriptor is not completion.

## Premise and known limits

Scout was read-only. Reports attest wrong-version (4.33.1 versus declared 4.35/4.36) and missing standalone import-root diagnostics; exact historical producer was not captured. Current pi-lens source has Lean language policy routed to LSP, whose producer is Lake or analyzer depending on locks/env. This is not sufficient evidence to assert which historical producer emitted the STOP. Reproduce current production entry points with process-boundary doubles before source changes; no need to provoke a real broken LSP.

Additional discovered seam: pi-lens `resolveLeanFallbackFlags` has no callers (`rg` over production/tests finds only definition), so repairing it alone is not a real caller witness.

## Failure list / test gate (before implementation)

1. Nested toolchain-only directory in Lake ancestor: resolver and worker agree on nearest Lean boundary; Lake ownership and compiler-pin identity are recorded separately.
2. Lake TOML root remains supported; explicit root override remains compatible.
3. Standalone module roots are admitted explicitly, never inferred from ancestors or global LEAN_PATH. Missing trusted target context is actionable unavailable; no diagnostic is silently cleaned.
4. Exact installed compiler A/B/A (4.35/4.36 can be mocked at process boundary), same workspace: command, cwd and module roots differ correctly; source errors are not replaced by version-mismatch hints.
5. Worker pin/context changes replace session; late reply/exit of retired child cannot contaminate/remove replacement. Existing build lock gate stays effective.
6. Sysroot A/B/A is namespaced by context, cwd/pin contents; missing prefix/header is unavailable, not fallback to host global compiler.
7. pi-lens launch witness uses owning producer and keeps project-root/trust/lock constraints. Untrusted project commands/env cannot be introduced through the context.
8. Generated-style C includes selected target only. Missing scoped context is actionable environment-unavailable. Ordinary C source failures remain diagnostics.

## Planned validation

- Pure root/descriptor Node tests first, then worker/sysroot process-boundary tests and existing relevant MCP suites.
- pi-lens targeted Lean server, trust and C compiler-runner suites only after scoped-owner decision; mock external process, not internal config/registry ownership.
- Stage C admitted shape is experimental `lsp.serverOverrides.lean.leanContext` with the same compilerPath/targetVersion/moduleRoots vocabulary. Existing registry compiler owns trust admission, including mixed-tier object provenance. The registered per-root override is consumed by Lean spawn and cpp-check, not a new global context cache. Default Lean server traits and root ceilings are preserved. An explicitly requested context that cannot be admitted or verified must not fall back to another compiler. Explicit context does not bypass analyzer/build locks. C fallback only applies this context to source that actually includes lean/lean.h; absent admission is a distinct actionable unavailable runner fault, not a source-error claim or clean result. No compiler include flags added globally. Actual compiler errors with valid context use unchanged diagnostic parser/classification. Legacy context-free ordinary C path is unchanged.

Stage C lifecycle/model assessment before edits: no service/session cache timing or generation semantics change. Config/registry resolves existing per-root payload; context is immutable within the registered server closure. No new state container. Existing service root and trust gates remain in charge. TLA coverage-map families will be assessed against the exact files; unchanged service lifecycle is not used as a reason to ignore any actual code-choice constant.
- Compile through existing local TypeScript; never install or mutate linked deps. Generated JS only via sanctioned workflow in detached worktree.
- Keep red/green transcripts, hashes, command manifests and open failures in NOTES.md/.repair-evidence. Independent review required; no adoption claim.

## Approved phased direction

Operator approved the narrowly typed admission surface. Stage A must be green before B, and A/B before C. MCP optional context remains backward compatible. No global or project-arbitrary command/env surface. Stage C uses existing pi-lens trust admission, preserves root and analyzer lock ceilings, and must have a real owning caller. Canonical merge/adoption remains separate.

Stage A root rule: nearest Lean boundary (Lake or toolchain marker) wins, so a nested toolchain-only workspace is not silently compiled through an outer Lake workspace. Root discovery is not compiler certification: pin contents separately identify the selected declared toolchain. Worker resolution reuses the root owner with its configured ceiling. Session producer argv and pin contents are identity axes. Sysroot probe uses root-scoped `lean --print-prefix`, bounded argv execution, without process-global prefix caching.

Stage B contract (before edits): `LeanContext { compilerPath, targetVersion, moduleRoots }` is supplied by a trusted host/exec caller, never auto-read from project files. Paths are absolute; compiler is an existing `lean` executable file; roots are existing directories; target is exact numeric Lean version (optional prerelease). Reject unknown keys, relative paths and malformed versions. Planned explicit invocations bypass Lake only when that caller explicitly supplies the compiler and admitted module roots; they do not evaluate project build code. Exact context replaces inherited Lean search-path/sysroot selection, never concatenates global LEAN_PATH. Bounded `--version` probe rejects target mismatch before source compilation, retaining source diagnostics on matching context. Missing context retains existing generic execution behavior but makes no target-certification claim. Context-specific FFI unavailable results name missing target headers. Constructors may accept trusted context; optional `lean_exec.context` and `lean_ffi.context` are backward-compatible typed MCP entry points. Worker context may change only through trusted host setter/constructor; this identity is included before reuse. Existing analyzer/lock selection cannot be bypassed by explicit context: incompatible analyzer selection returns actionable unavailable rather than a false certificate.
