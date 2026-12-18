# lean4-lsp-mcp Blueprint

## System Overview

`lean4-lsp-mcp` is a standalone Model Context Protocol (MCP) server and CLI suite for Lean 4 theorem proving, sub-5ms `.ilean` symbol navigation, C FFI cross-language inspection, and WASM-backed kernel/proof-fidelity diagnostics.

Core governance, documentation, and entry points:
- [README.md](./README.md): Feature overview, MCP tool catalog, and optional knowledge graph setup.
- [SPEC.md](./SPEC.md) & [USER_GUIDE.md](./USER_GUIDE.md): Formal specification and user/operator guide.
- [package.json](./package.json) & [.github/workflows/ci.yml](./.github/workflows/ci.yml): Build (`tsc`), test (`npm test`), Unicode policy (`tools/check-unicode.mjs`), WASM size gate (`tools/check-wasm-size.mjs`), and rule catalog parity (`tools/check-rule-catalog.mjs`).
- [apm.yml](./apm.yml): Agent Package Manager manifest declaring packaged skills and rules.

## Subdirectories & System Boundaries

- `src/`: TypeScript MCP server (`index.ts`), LSP worker/context/navigation (`project_root.ts`, `navigation.ts`, `outline.ts`, `graph_queries.ts`, `kuzu_graph.ts`), abstract interpretation & proof fidelity (`abstract_interpreter.ts`, `proof_fidelity_audit.ts`, `kernel_census.ts`), and `autoslim` / `tree-shake` engines.
- `bin/`: CLI entry points (`lean-lsp-mcp.js`, `lean-rules.js`, `lean-harvest.js`, `lean-autoslim.js`, `lean-tree-shake.js`).
- `rules/` & `data/`: Lean rule catalogs, ITP ontology data, and embedded `data/lean_analyzer.wasm`.
- `formal/`: TLA+ specifications (`TLA:11676`) for navigation lifecycle and worker concurrency invariants.
- `tools/`: CI gate scripts (`check-unicode.mjs`, `check-wasm-size.mjs`, `check-rule-catalog.mjs`) and vendored Unicode policy engine.
- `tests/` & `test/`: Node test suites covering LSP, `.ilean` confinement, navigation gates, WASM integration, and TLA+ lifecycle.

## Global Invariants

- **INV-001 Scoped Unicode Policy**: All repository text sources and docs must pass `node tools/check-unicode.mjs` with zero banned typographic or invisible Unicode characters.
- **WASM Size Budget**: `data/lean_analyzer.wasm` must pass `node tools/check-wasm-size.mjs` (`<= 163840` bytes).
- **Rule Catalog Parity**: Embedded `rules/` definitions must pass `node tools/check-rule-catalog.mjs`.
- **Admitted-Context Navigation Gate**: `lean_navigate` enforces `exact` vs `ambient` vs refusal modes (`LEAN_NAV_REQUIRE_EXACT=1` refuses non-exact contexts) and never exposes mutating LSP commands (`rename`, `executeCommand`, `codeAction` apply).
- **Artifact Hygiene**: `node_modules/` and graph archives (`*.kz`, `*.kuzu`, `*.kuzu.xz`) must never be committed or packed into the npm tarball.

## Global Side Effects

- `npm run build` compiles TypeScript sources into `dist/`.
- `lean_build` and `lean_exec` invoke `lake` / `lean` subprocesses in the target Lean workspace; `lean_counterexample_search` runs Plausible checks in an isolated scratch directory.

## System Verification

- Unicode gate: `node tools/check-unicode.mjs`
- WASM size gate: `node tools/check-wasm-size.mjs`
- Rule catalog parity: `node tools/check-rule-catalog.mjs`
- Build and full test suite: `npm run build && npm test`
