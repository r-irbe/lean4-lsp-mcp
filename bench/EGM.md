# bench Blueprint

## Interface

- `[driver.mjs:rpc]`, `[driver.mjs:callVerb]`: Benchmark driver sending JSON-RPC requests over stdio to measure MCP tool latency and throughput.
- `[stdio_probe.mjs:rpc]`, `[stdio_probe.mjs:callVerb]`: Lightweight stdio probe for MCP server responsiveness.
- `[corpus.lean]`: Benchmark Lean 4 corpus file.
- `[results.json]`: Recorded benchmark measurements.

## Invariants

- Benchmark scripts must target the built MCP server without mutating `corpus.lean` or `src/`.

## Side Effects

- Spawns the `lean4-lsp-mcp` server over stdio and writes benchmark metrics to stdout or `results.json`.

## Verification

- `node --check bench/driver.mjs && node --check bench/stdio_probe.mjs`
