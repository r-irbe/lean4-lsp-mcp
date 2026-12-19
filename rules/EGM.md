# rules Blueprint

## Interface

- `[rule-catalog.v1.json]`: Machine-readable catalog (`lean-rules-catalog.v1`) indexing all Lean lint and kernel-gate rules.
- `*.yml` rule definitions (including `lean-kernel-submission-gate.yml`, `lean-no-sorry-cheat.yml`, `lean-no-native-decide.yml`, `lean-no-uncertified-axiom.yml`, `lean-classical-leak.yml`, `lean-blueprint-annotation-hygiene.yml`, `lean-p2m-card-conformance.yml`): Declarative YAML rule specifications consumed by `lean-rules` and `proof_fidelity_audit.ts`.

## Invariants

- Every YAML rule file in `rules/` must have a matching, valid entry in `rule-catalog.v1.json` verified by `tools/check-rule-catalog.mjs`.

## Side Effects

- None; declarative rule catalog and YAML definitions.

## Verification

- `node tools/check-rule-catalog.mjs`
