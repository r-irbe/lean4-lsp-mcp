---
type: plan
status: implemented
date: 2026-12-10
topic: Guarded Lean project builds
---

# Guarded Lean project builds

## Goal

Add a `lean_build` tool that runs `lake build` without racing an active
workspace build and reports structured, bounded results.

## References

- Upstream `oOo0oOo/lean-lsp-mcp` `lean_build` tool description.
- Existing `LakeBuildGuard`, `FileWorkerManager`, and role allowlists.
- `proof-skills` engine pin and distribution gates.

## Scope

- Run optional `lake clean`, optional `lake exe cache get`, then
  `lake build`.
- Stop at the first failing step and record only executed commands.
- Bound output and support `LEAN_BUILD_TIMEOUT_MS`.
- Refuse to start when the build guard reports an active build.
- Restart the project LSP worker after a successful build.
- Expose the tool through role allowlists and package capabilities.

## Acceptance evidence

- `npm test` passes with an isolated `TMPDIR`.
- Fake-`lake` tests verify command order and stop-on-failure behavior.
- A disposable Lake project builds successfully with exit code 0.
- `buildProject` refuses a busy guard without invoking the runner.
- `proof-skills` engine-pin, structure, conformance, privacy, and full
  pytest checks pass.

## Distribution

- Branch: `feat/lean-build-20261210`.
- PR: `r-irbe/lean4-lsp-mcp#29`.
- Default `main` is updated only through the PR workflow.
