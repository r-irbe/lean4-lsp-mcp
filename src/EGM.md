# src Blueprint

## Interface

- `[index.ts:McpServer]`, `[index.ts:TOOL_DEFINITIONS]`, `[index.ts:FileWorkerManager]`, `[index.ts:Lean4IleanIndex]`, `[index.ts:LakeBuildGuard]`, `[index.ts:BitsetDAGIndex]`: Core MCP server, tool registry, per-file LSP worker manager, `.ilean` indexer, and build guard.
- `[navigation.ts:validateNavArgs]`, `[navigation.ts:buildNavRequest]`, `[navigation.ts:resolveNavMode]`, `[navigation.ts:boundNavResult]`, `[navigation.ts:NavRefusal]`: Admitted-context navigation gate (`exact` vs `ambient`), result bounding (`NAV_MAX_ITEMS = 500`, `NAV_MAX_JSON_BYTES = 262144`), and action sanitization.
- `[project_root.ts:resolveProjectRoot]`, `[project_root.ts:validateLeanContext]`, `[project_root.ts:planLeanInvocation]`: Lake project root discovery, `LeanContext` validation, and `elan` shim resolution.
- `[proof_fidelity_audit.ts:auditLeanProofFidelity]`: Source and kernel-profile proof fidelity auditor (`default` | `kernel` | `sair`).
- `[autoslim.ts:runKernelVerifiedAutoSlim]`, `[autoslim.ts:discoverAutoSlimCandidates]`, `[autoslim_engine.ts]`, `[autoslim_checkpoint.ts]`, `[autoslim_ranking.ts]`: Kernel-verified proof slimming pipeline.
- `[tree_shake.ts:TreeShakeReport]`, `[abstract_interpreter.ts]`, `[kernel_census.ts]`, `[graph_queries.ts]`, `[kuzu_graph.ts]`, `[sota_engines.ts]`, `[superopt_replay.ts]`, `[wavef3_proving_pipeline.ts]`, `[outline.ts]`, `[interactive.ts]`, `[build.ts]`, `[bounded_cache.ts]`, `[single_flight.ts]`, `[content_limits.ts]`, `[lean_source.ts]`: Supporting analysis, graph query, caching, and Lean source utilities.

## Invariants

- `navigation.ts` must never expose mutating LSP commands (`rename`, `executeCommand`, `codeAction` apply) and must refuse non-exact contexts when `LEAN_NAV_REQUIRE_EXACT=1`.
- All TypeScript files must pass `tsc` (`npm run build`) and INV-001 Unicode checks.

## Side Effects

- `FileWorkerManager` and `build.ts` spawn `lean` / `lake` subprocesses; `kuzu_graph.ts` reads/writes local Kuzu graph databases when enabled.

## Verification

- `npm run build && npm test`
