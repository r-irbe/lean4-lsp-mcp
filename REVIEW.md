# Isolated Lean environment prototype — independent review packet

Status: **REVIEW REQUIRED / NO ADOPTION**. Nothing staged, committed, pushed, or applied to canonical checkouts. This is a bounded prototype, not a claim that the historical diagnostic STOP or a real Lean LSP end-to-end failure has been reproduced/fixed.

## Why / scope

Make compiler identity, admitted module roots, session identity and generated-C runtime headers explicit without changing global defaults or allowing project-arbitrary commands/environment.

| Slice | Implemented | Actual witness | Not claimed |
| --- | --- | --- | --- |
| A: MCP root/pin identity | nearest Lake/toolchain boundary shared by root and worker resolution; pin-content identity; retired reply/exit fence; project-scoped sysroot lookup | Node worker/resync and FFI callers with fake child/process boundary; existing diagnostics/worker suites | Real LSP/kernel/target compatibility |
| B: exact context | `LeanContext { compilerPath, targetVersion, moduleRoots }`, bounded exact-version probe, explicit argv/env; optional public **`lean_exec.context` and `lean_ffi.context` only** | actual `McpServer.executeTool` A/B/A and mismatch/source-error witnesses; host `FileWorkerManager.setLeanContext` A/B/A sessions | No context args on diagnostics/goal tools; no exec-request-to-worker configuration side effect |
| C1: pi-lens producer | experimental typed `lsp.serverOverrides.lean.leanContext` admitted by existing registry/source-trust owner; registered Lean spawn consumes it | real config discovery/schema/provenance/registry, process/launcher boundary doubles | No markerless LSP admission; no analyzer/lock bypass; no live config reload |
| C2: generated C | existing CPP runner consumes same admitted registry context; exact compiler prefix/header; target-only `-I`/`/I`; absent/invalid context is actionable unavailable | actual runner A/B/A include argv, source error, missing context/version/header, MSVC and ordinary C cases; real synthetic ledger sink assertion | No global includes, generated compile database, leanc build or native ABI certification |

A supplied markerless standalone module root is admitted explicitly. No directory name guesses a compiler target; no global LEAN_PATH is appended. Installed target versions 4.35.0 and 4.36.0-rc1 are represented by process-boundary fixtures, **not executed**. Source diagnostics remain findings under matching context. No network, install, defaults/pins, secret-bearing config copy, canonical source write or <client-repo> fallback.

## Source and original-checkout identity

- MCP detached HEAD: `77c3844ca96f0f740729465c8ac39412b2edfced`.
- pi-lens detached HEAD: `48a4240df5da9e3de4e74e4a1ce0d4d2ba7633dc`.
- Canonical MCP inherited 101-line index patch was **not copied**. Its initial and final binary-diff SHA-256 both equal `b8f7f93b9639647dcbb6aa71661e819e6a29bbc957b5ae9720870ac0a94f3cdd`; canonical index source SHA-256 both equal `0ed08b6eff97fd2cd0cc8fd87b616229e29c1678aea9af4e0532953ad01178a2`.
- Canonical MCP remains dirty in the original README/instructions/package/index and pre-existing untracked paths; original pi-lens remains clean. No reset/checkout/staging occurred. Repair diff is relative to detached bases and recorded separately in `.repair-evidence/source-manifest.json`.
- Existing dependency installations are read-only symlinks (`node_modules`, plus pi-lens `grammars`); **not adoption files**. No package-manager writer ran. Vitest used `--cache=false`, private worktree HOME/TMPDIR and bounded workers.
- All generated JS was produced by TypeScript in the owned worktree. pi-lens base `build` configuration emits to dist in this checkout; supervisor-approved `.repair-evidence/tsconfig.in-place.json` changes only output location for source-adjacent test twins, without editing package config/AGENTS. Freshness checks were never disabled. JSON schema artifact was derived from authoritative schema data, preserving unrelated artifact formatting.

## Validation results — do not flatten these to all-green

| Command / gate | Result | Evidence |
| --- | --- | --- |
| MCP `node node_modules/typescript/bin/tsc` | PASS | `.repair-evidence/final-build.log` (exit 0) |
| MCP seven selected Node test files, serial | **18/18 PASS**, no skipped cases | `.repair-evidence/final-tests.log` |
| pi-lens approved in-place production compile | PASS | `../pi-lens/.repair-evidence/final-build.log`; baseline restore compile also exit 0 |
| pi-lens full `tsc --project tsconfig.json --noEmit` | **FAIL / full gate blocked** | `../pi-lens/.repair-evidence/final-types.log` |
| pi-lens three changed test files, narrow noEmit config | PASS, does **not** discharge full gate | `../pi-lens/.repair-evidence/final-changed-tests-types.log` |
| pi-lens final seven related suites (own context, Lean producer, CPP, trust, existing compilers, schema, session-root eviction) | **43/43 PASS** with normal generated freshness checks | `../pi-lens/.repair-evidence/final-own-tests.log` |
| pi-lens expanded eight-suite run including tool-cwd | **71/72; one FAIL** | `../pi-lens/.repair-evidence/final-tests.log` |
| Same tool-cwd suite against exact detached-HEAD production sources | **28/29; same assertion FAIL** | `../pi-lens/.repair-evidence/baseline-tool-cwd/{checkpoint.json,base-tests.log}` |
| changed pi-lens TS formatting | PASS | `../pi-lens/.repair-evidence/final-format.log` |
| both worktree diff whitespace and staged-file checks | PASS | final source manifest |

Full root typecheck errors: missing installed `fast-check` (declared `^4.10.2`) in four unchanged property suites and their inferred-any fallout; `createToolContext` not present on the installed ExtensionRunner type in unchanged index test files (three diagnostics). See `../pi-lens/.repair-evidence/full-typecheck-unchanged-inputs.json` for matching current/HEAD file hashes and dependency-absence evidence. This is **not** a complete baseline typecheck under a full dependency closure, so no blanket no-regression conclusion is drawn. No installs, stubs, exclusions on the full command, or unrelated API repairs.

The extra tool-cwd failure expected `<fixture>/repo/nested/src`, received `<fixture>/repo`. A supervisor-approved control temporarily replaced the three tracked production TS files with exact detached HEAD versions and removed the new helper source; the baseline compiled and failed the **same named assertion** under the same HOME/TMPDIR/cache flags. All four source byte hashes and generated hashes were restored/regenerated and verified in `baseline-tool-cwd/checkpoint.json`. This attributes that assertion only under this isolated fixture layout; it does not make the broader gate pass.

Full npm test/lint/build:dist and real Lean/LSP/native-build integration are **not claimed**. No live test was enabled to obtain a misleading green result from a different mode.

## Regression and mutation evidence

Red-before-fix transcripts: MCP `.repair-evidence/stage-a-red.log`, `stage-b-red.log`; pi-lens `.repair-evidence/stage-c-red.log`. Some original pre-feature schema assertions fail because context did not exist; do not count a missing-field TypeError as behavioral mutation proof. Additional actual-caller rejected-schema fallback was red-reproduced separately in pi-lens `stage-c-invalid-context-red.log` (explicitly rejected context incorrectly launched ambient Lake), then green after presence-only loader metadata retained the refusal. Config values are not copied into that metadata.

The repository's mandatory `scripts/mutate.mjs` was **not run**: its dirty-source requirement and built-output runner without cache-control conflict with no commits/shared-dependency writes. Supervisor approved a documented, bounded **source-only alternative**, not a claim that the standard gate passed. Harness compiles authoritative TS, runs normal named tests/cache=false, restores exact source bytes and regenerates; scripts never hand-edit JS or weaken freshness/policy.

Seven unique compile-valid mutants killed by intended caller assertions:

| Mutant | Exact intended witness | Evidence directory |
| --- | --- | --- |
| outer-Lake-first root selection | `nested toolchain boundary resolves consistently without an outer Lake environment` | `.repair-evidence/mutations` |
| ignore environment fingerprint for live session reuse | `session pin A/B/A and late exit do not reuse or remove another environment` | `.repair-evidence/mutations` |
| omit version admission | `loads a trusted typed Lean context into the registered producer without global module roots` | `.repair-evidence/mutations-attempt-2` |
| substitute cwd include for target prefix | `uses only the admitted A/B/A target includes and preserves genuine C errors` | `.repair-evidence/mutations-attempt-2` |
| remove project-source trust refusal | `refuses project Lean context under untrusted or unknown pi trust without falling back to ambient Lake` | `.repair-evidence/mutations-attempt-2` |
| discard requested-context presence | `does not fall back to ambient Lake when the schema rejects an explicitly requested context` | `.repair-evidence/mutations-attempt-2` |
| bypass generated-C admission via runtime-valid changed predicate | `reports actionable environment-unavailable rather than a target source error without context` | `.repair-evidence/mutations-attempt-3` |

Attempt 1 stopped for stale expected test-title metadata after two valid kills; its wrong-version mutant's runtime assertion failures were retained but are counted only after the verified attempt-2 rerun. Attempt 2's constant-false generated-context mutant caused TypeScript narrowing errors: **COMPILE INVALID, NOT A KILL**. Both stops/checkpoints were preserved and supervisor directions obtained. Attempt 3's single runtime-valid retry compiled/killed; checkpoint is `restored-and-green`. Source/generated hashes and subsequent normal tests verify restoration. This is selected critical mutation coverage, **not exhaustive proof of every new guard**.

## Test assessment / additions

- MCP `tests/test_lean_environment.mjs`: root-versus-pin consistency; A/B/A pin/session retirement and late child events; explicit host context/module-root changes and missing admission; project-scoped FFI. No existing test removed.
- MCP `tests/test_lean_context.mjs`: actual exec and FFI callers, A/B/A target/env/argv, version versus source errors, validation (including canonical symlink delimiter), compatible optional schema. No existing test removed.
- MCP `tests/test_diagnostics_ready.mjs`: mock sessions retain manager identity for the new retired-session gate; readiness assertions unchanged.
- pi-lens `tests/clients/lsp/lean-server.test.ts`: actual config/schema/trust/registry to producer; mismatch, locks, malformed requested context, mixed-tier provenance and unknown/untrusted sources. Existing builtin/lock cases retained.
- pi-lens `tests/clients/dispatch/runners/cpp-check-lean-context.test.ts`: owning registry context reaches actual fallback runner; selected headers only, source findings retained, no-context/unavailable separation, real synthetic ledger sink, comment/string non-dependencies, MSVC argv and ordinary C.
- pi-lens `tests/clients/lean-context.test.ts`: validator canonical-path contract and ambient-env replacement/deletion semantics (launcher's ambient merge cannot reintroduce selection keys).

No test removal/redundancy claim. External processes/launcher are doubled; internal config/registry/root/runner owners are real. No live compiler proof or all-mocks-only application closure claim.

## Change outline / blast radius / formal assessment

```text
MCP executeTool(exec/ffi) -> project_root context planner/version check -> execFileSync
MCP diagnostics/goal/resync -> shared root owner -> fingerprinted worker generation
pi-lens config discovery/schema/provenance -> registry admission -> registered Lean spawn -> launchLSP
pi-lens CPP fallback -> same admitted registry override -> exact compiler prefix/header -> native compiler argv
```

`module_report` is unavailable in this worker's strict tool allowlist; no graph-tool result is invented. Static imports/callers were inspected. Config-schema reaches all three existing config projections; explicit fields are opt-in and default enumerable projection remains unchanged. Registry payload consumers include LSP client acquisition and CPP fallback; old Lean server traits/root ceilings remain unchanged. Node worker/root changes affect existing interactive calls; standalone context args are limited to exec/FFI.

No pi-lens modified runtime file is directly mapped in `formal/coverage-map.json`; service/session lifecycle timing and cache-key semantics were not changed there. Therefore no pi-lens TLA code-choice constant/model changes are asserted necessary. MCP lifecycle is a different repository and has actual fake-child replacement/late-event tests, not a borrowed pi-lens model proof.

Hot-path cost is **not microbenchmarked**. New explicit Lean spawn adds one bounded version probe; generated C adds two bounded probes (2s/64KiB each) plus header existence and argv include planning. Admission bounds module roots at 32. CPP normally consumes existing content facts; if absent, it reads the file (no new separate file-size cap). Final test wall time is recorded, but is not a production latency/PMU delta. Review should assess that read/probe overhead before adoption.

## Observability

- `lsp-registry-decision`: existing degradation/latency sink observes trust refusal and invalid context (`clients/lsp/config.ts:1061`, `:1070`). Malformed whole-field schema rejection also uses existing config validation records; presence metadata preserves the actual spawn refusal without storing values.
- `runner-empty-result`: existing degradation/latency sink, `mode: lean-context-unavailable`, plus actionable runner failureMessage and warning diagnostic (`clients/dispatch/runners/cpp-check.ts:269`). A real isolated synthetic ledger sink is asserted after flush; no real telemetry copied.
- LSP runtime context/version/lock failures reject spawn and follow existing client-registry `spawn_failed` widget state and session-start log catch (`clients/lsp/client-registry.ts:1488`). No new structured environment-specific LSP failure class; direct registered-caller rejection is tested, full client lifecycle/error delivery not live-tested.
- MCP tool errors/unavailable strings and environment fingerprints are observable through existing tool/session status paths; no diagnostic suppression or silent clean classification introduced.

## Class sweep

Defect shape: compiler/import/sysroot context inferred from ambient/global state rather than admitted producer identity. Whole-tree production sweep:

```sh
rg -n --glob '*.{ts,mjs}' 'LEAN_PATH|--print-prefix|lake.*serve|lean/lean\.h' clients tools mcp scripts index.ts
```

Complete output: `../pi-lens/.repair-evidence/lean-context-class-sweep.txt`. Runtime members: new shared `clients/lean-context.ts`; unchanged LeanServer producer; legacy exported `resolveLeanFallbackFlags` in `clients/lsp/server.ts` (definition-only, no owning caller found). Other matches are wait-policy labels/comments and smoke-suite availability descriptions. New LSP/CPP consumers fold onto one admitted leaf/registry seam. Legacy fallback export stays distributed/unchanged because no production caller uses it and changing a dead helper is not a substitute for repairing actual callers; retirement/global fallback API cleanup is outside this prototype.

## Residual risks / review gate

1. Full pi-lens typecheck/lint is blocked; expanded suite has qualified baseline failure. Subset green does not discharge these gates.
2. Historical STOP producer is unresolved; no real LSP, compiler, module artifact compatibility, full native build or ABI verification.
3. Host worker context is not a public diagnostics/goal tool argument; config changes require normal reload, not live session identity reconfiguration in pi-lens.
4. Generated-C recognition is intentionally limited to Lean's first-live-include shape, not arbitrary C translation-unit context; no automatic compile databases or global headers. CPP missing-content fallback read/probe overhead needs production review.
5. Mandatory canonical mutation tool was not executed; approved alternative covers seven critical decisions, not all guards.
6. Read-only dependency/grammar symlinks and `.probe-home`/tmp/audit/evidence scratch are NOT adoption payload. No artifacts are to be adopted until independent reviewer accepts scope, remaining gates and protocol variances.

Recommended next step: independent source/evidence review against both detached bases, explicitly decide whether the two failed broader validation gates and bounded mutation-tool variance are acceptable for a prototype handoff. Any canonical adoption or real target/LSP run needs a separate approved step; do not treat this packet as that approval.
