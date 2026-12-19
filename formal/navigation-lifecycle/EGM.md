# formal/navigation-lifecycle Blueprint

## Interface

- `[NavigationLifecycle.tla:Init]`, `[NavigationLifecycle.tla:Next]`, `[NavigationLifecycle.tla:Spec]`: TLA+ state machine modeling `lean_navigate` request lifecycle, worker admission, cancellation, and reset transitions.
- `[NavLifecycleAsBuilt.cfg]`: TLC model configuration checking the as-built navigation lifecycle specification.
- `[MutNavDropSurvivor.cfg]`, `[MutNavLateCapture.cfg]`, `[MutNavNoBeforeReset.cfg]`, `[MutNavSpawnBeforeAdmission.cfg]`: Mutation-check TLC configurations verifying safety invariants catch lifecycle regressions.

## Invariants

- `TypeOK` and `Spec` safety invariants must hold under `NavLifecycleAsBuilt.cfg` and fail as expected on mutation configs.
- No worker spawns before admission or survives post-reset drop transitions.

## Side Effects

- Running TLC model checking writes temporary state-space artifacts under the TLC work directory.

## Verification

- `node --test test/tla_navigation_lifecycle.test.mjs` (or TLC against `NavigationLifecycle.tla` and `NavLifecycleAsBuilt.cfg`)
