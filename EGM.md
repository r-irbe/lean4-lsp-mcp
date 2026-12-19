# lean4-lsp-mcp Blueprint

## Interface

`lean4-lsp-mcp` is a standalone Model Context Protocol (MCP) server and CLI suite for Lean 4 theorem proving, sub-5ms `.ilean` symbol navigation, C FFI cross-language inspection, and WASM-backed kernel/proof-fidelity diagnostics.

Core governance, documentation, and entry points:
- [README.md](./README.md): Feature overview, MCP tool catalog, and optional knowledge graph setup.
- [SPEC.md](./SPEC.md) & [USER_GUIDE.md](./USER_GUIDE.md): Formal specification and user/operator guide.
- [package.json](./package.json) & [.github/workflows/ci.yml](./.github/workflows/ci.yml): Build (`tsc`), test (`npm test`), Unicode policy (`tools/check-unicode.mjs`), WASM size gate (`tools/check-wasm-size.mjs`), and rule catalog parity (`tools/check-rule-catalog.mjs`).
- [apm.yml](./apm.yml): Agent Package Manager manifest declaring packaged skills and rules.

Subdirectory blueprints:
- [src/EGM.md](./src/EGM.md): TypeScript MCP server, LSP worker/context/navigation, abstract interpretation, proof fidelity, and `autoslim` / `tree-shake` engines.
- [bin/EGM.md](./bin/EGM.md): CLI entry points (`lean-lsp-mcp.js`, `lean-rules.js`, `lean-harvest.js`, `lean-autoslim.js`, `lean-tree-shake.js`).
- [rules/EGM.md](./rules/EGM.md): Lean rule catalogs (`rule-catalog.v1.json`) and YAML rule definitions.
- [formal/EGM.md](./formal/EGM.md): TLA+ specifications ([formal/navigation-lifecycle/EGM.md](./formal/navigation-lifecycle/EGM.md)) for navigation lifecycle and worker concurrency invariants.
- [tools/EGM.md](./tools/EGM.md): CI gate scripts and vendored Unicode policy engine ([tools/vendor/EGM.md](./tools/vendor/EGM.md)).
- [bench/EGM.md](./bench/EGM.md): Stdio MCP benchmark drivers and corpus.

## Invariants

- **INV-001 Scoped Unicode Policy**: All repository text sources and docs must pass `node tools/check-unicode.mjs` with zero banned typographic or invisible Unicode characters.
- **WASM Size Budget**: `data/lean_analyzer.wasm` must pass `node tools/check-wasm-size.mjs` (`<= 163840` bytes).
- **Rule Catalog Parity**: Embedded `rules/` definitions must pass `node tools/check-rule-catalog.mjs`.
- **Admitted-Context Navigation Gate**: `lean_navigate` enforces `exact` vs `ambient` vs refusal modes (`LEAN_NAV_REQUIRE_EXACT=1` refuses non-exact contexts) and never exposes mutating LSP commands (`rename`, `executeCommand`, `codeAction` apply).
- **Artifact Hygiene**: `node_modules/` and graph archives (`*.kz`, `*.kuzu`, `*.kuzu.xz`) must never be committed or packed into the npm tarball.

## Side Effects

- `npm run build` compiles TypeScript sources into `dist/`.
- `lean_build` and `lean_exec` invoke `lake` / `lean` subprocesses in the target Lean workspace; `lean_counterexample_search` runs Plausible checks in an isolated scratch directory.

## Verification

- Unicode gate: `node tools/check-unicode.mjs`
- WASM size gate: `node tools/check-wasm-size.mjs`
- Rule catalog parity: `node tools/check-rule-catalog.mjs`
- Build and full test suite: `npm run build && npm test`
