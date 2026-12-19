# formal Blueprint

## Interface

- Formal TLA+ specifications for `lean4-lsp-mcp` concurrency and navigation lifecycle safety.
- Subdirectory: [navigation-lifecycle/EGM.md](./navigation-lifecycle/EGM.md).

## Invariants

- All TLA+ specifications must remain synchronized with the runtime state machine in `src/navigation.ts` and `src/index.ts`.

## Side Effects

- None; specification and TLC configuration files only.

## Verification

- See [navigation-lifecycle/EGM.md](./navigation-lifecycle/EGM.md).
