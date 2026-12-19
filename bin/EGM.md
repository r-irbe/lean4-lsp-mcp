# bin Blueprint

## Interface

- `[lean-lsp-mcp.js]`: Primary MCP stdio server CLI binary.
- `[lean-rules.js]`: CLI runner for Lean rule catalog linting.
- `[lean-harvest.js]`: CLI for harvesting theorem/proof corpus artifacts.
- `[lean-autoslim.js]`: CLI wrapper for kernel-verified AutoSlim proof compression.
- `[lean-tree-shake.js]`: CLI wrapper for dependency tree-shaking analysis.
- `[lean-architecture.mjs]`: Architecture and dependency inspection CLI.
- `[lean-analyzer]`: Launcher script delegating to the native `lean_analyzer` binary or WASM bridge.

## Invariants

- CLI entry points must resolve compiled `dist/` or `src/` modules cleanly and exit non-zero on invalid arguments or gate failures.

## Side Effects

- `lean-lsp-mcp.js` communicates over stdio JSON-RPC and spawns Lean/Lake worker processes; `lean-autoslim.js` may write checkpoints or verified patches when configured.

## Verification

- `npm run build && node --check bin/lean-lsp-mcp.js bin/lean-rules.js bin/lean-harvest.js bin/lean-autoslim.js bin/lean-tree-shake.js bin/lean-architecture.mjs`
