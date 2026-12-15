# Declarative Lean 4 AST-Grep & Lint Rules

This directory holds 16 universal core declarative lint rules (`--profile=core` / `--profile=default`) plus 8 profile-scoped opt-in domain rules (`--profile=kernel|fluid-pde|p2m|all`, 24 rules total). Use `lean-rules` (bundled with `lean4-lsp-mcp`) to scan `.lean` source files or directories against this rule catalog:

```bash
lean-rules [files-or-dirs...] [--profile=core|default|kernel|fluid-pde|p2m|all] [--min-severity=warning|error|info|hint] [--json]
```

## Two-Tier Profile & Path Scoping (`profiles` & `paths`)

- **Core / Default (`--profile=core` or `--profile=default`, 16 rules)**: Universal Lean 4 soundness, trust-base, and tactic-hygiene rules without `profiles:` tags.
- **Kernel (`--profile=kernel`, 18 rules)**: Core rules + `rule-lean-kernel-submission-gate`, `rule-lean-naming-hygiene`.
- **P2M (`--profile=p2m`, 17 rules)**: Core rules + `rule-lean-p2m-card-conformance` (scoped via `paths: ["**/Theorems/**", "**/Interface/**"]`).
- **Fluid-PDE (`--profile=fluid-pde`, 21 rules)**: Core rules + the 5 continuum PDE envelope guards (`rule-lean-no-unbounded-{gevrey-norm,logarithmic-gradient,piola-drift,reynolds-stress,swirl-amplification}`).
- **All (`--profile=all`, 24 rules)**: Evaluates all universal and profile-scoped rules (honoring per-rule `paths:` globs when present).

## Rule catalog (`rule-catalog.v1.json`)

`rule-catalog.v1.json` is the machine-readable index of this directory: one entry per rule
YAML with `rule_id`, `file`, `family` (`reliability|maintainability|performance|security`),
`canonical_concept`, `severity_default`, `confidence` and `status`. Consumers that cannot
parse YAML (for example stdlib-only Python gates in `proof-skills`) resolve rule ids against
it.

`node tools/check-rule-catalog.mjs` (CI and `npm test`) fails when the two drift: a YAML
without an entry, an entry without a YAML, a severity or file mismatch, duplicate ids or
concepts, or a YAML that `lean-rules` would silently skip (`language` not exactly `Lean`,
missing `id` or `rule`). Adding a rule therefore means adding its catalog entry in the same
change.

## Code vs prose (`scope`)

`lean-rules` matches a rule's regex against **masked code**: comments (`--`,
nested `/- ... -/`) and string literals are blanked out first, with newlines
preserved so line numbers are unchanged. A soundness rule therefore cannot fire
on a comment that *says* "No `sorry`, no `admit`" and cannot be blinded by a
`sorry` hiding inside a docstring.

A rule that genuinely targets prose opts in explicitly:

```yaml
scope: any      # match raw file text (comments and strings included)
```

Default is code-only. If you add a rule about comment markers or docstring
wording, set `scope: any`; otherwise leave it out.

## Rule Categories & Core Invariants

1. `rule-lean-no-uncertified-axiom`:
   - Enforces the 0-axiom sound verification invariant by flagging any ad-hoc `axiom` declaration.

2. `rule-lean-no-raw-float`:
   - Flags IEEE 754 raw hardware floats (`Float`, `Float32`, `Float64`) in formal specifications where exact integer, rational, or real arithmetic is expected.

3. `rule-lean-no-sorry-cheat`:
   - Flags `sorry`, `cheat`, or `admit` tactics in Lean source files, enforcing the 0-sorry verification invariant.

4. `rule-lean-no-unbounded-heartbeats`:
   - Flags `set_option maxHeartbeats 0` or limits exceeding 1,000,000 to prevent runaway CPU exhaustion and unbounded proof compilation stalls.

5. `rule-lean-max-import-depth`:
   - Flags deeply nested module imports (5 or more path segments) and direct imports into internal/private modules to protect modular encapsulation and build latency.

6. `rule-lean-p2m-card-conformance`:
   - Enforces lightweight theorem interface cards in `Theorems/` or `Interface/` that delegate proofs directly rather than inlining multi-step tactic scripts.

7. `rule-lean-no-trailing-tactic-semicolon`:
   - Flags redundant trailing semicolons in tactic scripts to prevent unconstrained elaborator sub-goals and fragile proof branching.

8. `rule-lean-no-redundant-idempotent-tactic`:
   - Consolidated parameterized rule flagging back-to-back identical idempotent tactic invocations (`simp`, `ring`, `omega`, `norm_num`, `decide`, `bv_decide`, `aesop`, `trivial`, `rfl`, `abel`, `linarith`, `positivity`, `funext`, `congr`, `ext`, `tauto`, `exact`, `assumption`, `contradiction`, `dsimp`, `push_neg`, `norm_cast`, `ring_nf`).

9. `rule-lean-no-unanchored-unfolding`:
   - Flags unanchored `dsimp` followed immediately by bare `simp` on complex function types, encouraging explicit `change` or `show` target horizons.

10. `rule-lean-no-unbounded-gevrey-norm`:
    - Flags unanchored Gevrey regularity norm manipulations without explicit analyticity radii or envelope ceilings.

11. `rule-lean-no-unbounded-logarithmic-gradient`:
    - Flags unanchored logarithmic gradient estimates without explicit Sobolev embedding constants.

12. `rule-lean-no-unbounded-piola-drift`:
    - Flags unanchored Piola coordinate deformations without Jacobian boundedness.

13. `rule-lean-no-unbounded-reynolds-stress`:
    - Flags unanchored Reynolds stress or turbulent cascade production without dissipation bounds.

14. `rule-lean-no-unbounded-swirl-amplification`:
    - Flags unanchored axisymmetric swirl amplification without critical bifurcation bounds.

15. `rule-lean-blueprint-annotation-hygiene`:
    - Enforces clean blueprint annotation formatting.

16. `rule-lean-pedagogical-docstring-quality`:
    - Flags vacuous docstrings that merely restate the declaration name without mathematical explanation.

17. `rule-lean-no-native-decide`:
    - Flags `native_decide`, `decide!`, and `decide +native` (`Lean.ofReduceBool`), enforcing kernel-checked reduction (`decide`, `decide +kernel`, `rfl`, `omega`).

18. `rule-lean-classical-leak`:
    - Flags unscoped module-root `open Classical` or `attribute [instance] Classical.propDecidable` outside `section ... end` or `open scoped Classical in`.

19. `rule-lean-proof-length`:
    - Flags ordinary `theorem` and `lemma` tactic bodies exceeding 500 nonblank code lines.
    - The `theorem-proof` scope matches each masked tactic body separately and reports its declaration line. Source indentation bounds the scan. Lean elaboration governs unusual syntax.

20. `rule-lean-public-docstring-mandate` (`severity: info`, `scope: any`):
    - Opt-in (`--min-severity info`) check that non-`private` `def`/`theorem`/`lemma` declarations carry a preceding `/-- ... -/` docstring.

21. `rule-lean-simp-unbundle-hazard`:
    - Flags `@[simp]` on `*_apply` or `*_symm_apply` equivalence projection lemmas to prevent simp expansion loops.

22. `rule-lean-undergeneral-universe`:
    - Flags polymorphic declarations (`.{u, ...}`) that bind parameters to bare `Type` (`Type 0`) instead of `Type u`.

## Profile-Scoped Rules (`--profile=kernel`)

23. `rule-lean-kernel-submission-gate` (`profiles: [kernel]`, `severity: error`):
    - Enforces kernel submission gates beyond universal `sorry`/`axiom`/`native_decide` checks by flagging `bv_decide` (`Lean.ofReduceBool`), `partial` or `unsafe` declarations, `@[implemented_by ...]`, and `@[extern ...]`.

24. `rule-lean-naming-hygiene` (`profiles: [kernel]`, `severity: warning`, `scope: any`):
    - Flags invisible zero-width or bidirectional Unicode format characters, non-leading `U+FEFF` BOM characters (offset >= 1), mixed Cyrillic/Greek confusable homoglyphs in identifiers, and local workstation paths (`/home/<user>`, `/Users/<user>`, `C:\Users\<user>`).
