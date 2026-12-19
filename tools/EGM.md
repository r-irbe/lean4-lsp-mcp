# tools Blueprint

## Interface

- `[check-unicode.mjs:checkUnicodeTree]`, `[check-unicode.mjs:loadPinnedEngine]`: CI Unicode policy gate enforcing INV-001 across repository files.
- `[check-wasm-size.mjs:checkWasmSize]`, `[check-wasm-size.mjs:MAX_WASM_BYTES]`: Enforces the `163_840` byte ceiling on `data/lean_analyzer.wasm`.
- `[check-rule-catalog.mjs:checkRuleCatalog]`, `[check-rule-catalog.mjs:DEFAULT_RULES_DIR]`: Validates `rules/rule-catalog.v1.json` parity against YAML rule files in `rules/`.
- `[update-unicode-engine.mjs]`: Updates the vendored Unicode policy engine in `tools/vendor/`.
- `[CompiledCone.lean]`: Lean helper for compiled dependency cone inspection.
- Subdirectory: [vendor/EGM.md](./vendor/EGM.md).

## Invariants

- `node tools/check-unicode.mjs`, `node tools/check-wasm-size.mjs`, and `node tools/check-rule-catalog.mjs` must all exit `0` on clean commits.

## Side Effects

- `update-unicode-engine.mjs` overwrites files under `tools/vendor/` when explicitly run.

## Verification

- `node tools/check-unicode.mjs`
- `node tools/check-wasm-size.mjs`
- `node tools/check-rule-catalog.mjs`
