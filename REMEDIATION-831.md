# Review 831 remediation — isolated prototype, re-review required

The prior `REVIEW.md` and both prior `.repair-evidence/` trees are historical, sealed evidence. This packet supersedes **neither their contents nor their recorded outcomes**. New work/evidence lives under `.remediation-831/` in the two owned detached worktrees. Canonical checkouts were not edited; no staging, installation, commit, push, adoption, global environment changes, or actual compiler/LSP compatibility claim.

## Scope / approved interpretation

Original operator wording: **“try to fix the malformed, perhaps idea is great, but there just is a some issue!”** This means investigate representation/normalization loss and preserve legitimate valid partial tier merges, not reject the context idea. It does not authorize guessing, coercing malformed requests, new arbitrary env/command APIs, whitelisting unknown fields, discarding source errors, or bypassing trust. The new SPEC and supervisor decisions constrain the implementation.

| Finding | Narrow remediation | Caller evidence |
|---|---|---|
| F1 — read-only FFI selected a request executable | Existing `McpServer(projectRoot, context)` is the **sole** FFI executable admission owner. Raw request context requires prior constructor admission and exact normalized three-field match **before any executable probe**. No host admission ⇒ no request-selected executable. `lean_exec` remains a separately authorized execution tool. All FFI aliases route through this check; no new registration API. | `tests/test_ffi_admission.mjs`: real `handleMessage` wire path, project fixture compiler, zero process calls on all denied aliases, admitted exact context succeeds, mismatched roots denied, separate exec route works. |
| F2 — lossy normalization hid higher malformed input behind global A | `config-resolve.ts` computes bounded three-axis rejection provenance **before** normalization drops invalid leaves/array members. Each malformed contribution is atomic over its supplied axes; malformed whole/unknown shape affects all three. Only explicit valid higher replacements recover affected axes. Metadata retains tier/file/key, never config values. No unrelated resolved values/schema-wide behavior changed. | Real `loadLSPConfig` → `compileLspRegistry` → registered Lean spawn **and** CPP runner, with global A genuinely loaded through `PI_LENS_CONFIG_PATH`. Whole `42`, bad leaf and mixed-type roots all refuse before probes; valid partial merge, full higher recovery, and atomic partial recovery pass. |
| F3 — content-provider null crashed scanner | Respect actual `file.content: string \| null` and normalize failed-read null only for recognition; preserve the ordinary compiler verdict. | Real file provider → real FactStore → CPP runner with a missing `.c` target: native unreadable-source diagnostic, not scanner exception/clean result. |
| F4 — realpath changed argv0 and broke revalidation | Explicitly reject compiler paths whose realpath differs from normalized absolute spelling, in both repos, at first admission. Direct binaries validate idempotently. Module-root canonicalization remains separate. | Direct `lean` → `lean-real` fixture, pure round-trip, actual MCP exec/FFI wire and worker setter, plus actual Pi registry/CPP refusal. No probe on unsupported alias. This deliberately does **not** support every elan launcher path. |
| F5 — regex masked malformed/commented C directives | Pair header delimiters, require a complete logical literal include, use horizontal directive whitespace, splice LF/CRLF before recognizing comments. No general preprocessor/macro expansion. | Wrong delimiters, physical newline after `#`, trailing junk and continued `//` comments retain native source findings; supported quoted and spliced literal directives require admitted environment. |

New source-named Pi test: `tests/clients/dispatch/runners/cpp-check-review831.test.ts`. Existing MCP context tests now obtain FFI context from the constructor rather than treating a request as admission. Documentation distinguishes the privilege owners and states symlink limitations. Worker context documentation now names the actual instance setter signature.

## Red → green / current gates

- MCP pre-fix new witnesses **3/3 red**. Corrected-global Pi pre-fix **12/15 red**, including all three actual mixed-tier fallbacks; valid partial/full-recovery controls already passed. Preliminary fixture log retained: `PI_LENS_HOME` does not select the global config file in this version, so it was corrected to the documented file override before the authoritative red run. No false evidence of loaded global A is claimed.
- Final MCP production compile **PASS**, selected normal tests **21/21 PASS**, no skips.
- Final Pi approved in-place production compile **PASS**; narrow four-test-file typecheck **PASS**; **12 normal related suites / 290 tests PASS**, including resolver, golden layouts, all config projections, trust, schema and eviction. Normal generated-JS freshness setup enabled; JS emitted by compiler only.
- Formatting and diff whitespace checks **PASS**. Hashes bind current source, generated twins, full cumulative source patches and new evidence. Empty indexes and read-only canonical identities are recorded in the new manifest.
- **Full Pi root typecheck freshly FAILS**, with missing `fast-check`/inferred-any and unchanged SDK-test `createToolContext` diagnostics. No stubs, installs, exclusions or unrelated test repairs were used to call that gate green.
- The prior expanded tool-cwd run and its exact-base reproduction remain a **qualified, unfixed historical failure**. They are preserved, not counted in the 290 passing selection and not rerun as a new broad-green claim.

Exact commands, outcomes and log locations: `.remediation-831/commands.json`. New source/evidence hashes and seal verification: `.remediation-831/manifest.json`. These are additive to, not rewrites of, the old manifests.

## Bounded guard mutation evidence

Six current-source critical mutants, **seven compile-valid intended caller witnesses**:

1. FFI no-host admission bypass — exact wire assertion; accepted attempt-2 checkpoint.
2. FFI exact-context bypass — exact constructor-admitted-context wire assertion; same checkpoint.
3. Pre-merge rejection removal — malformed-global-fallback actual caller assertion.
4. Null treated as generated Lean dependency — native unreadable-file verdict assertion.
5. Direct-compiler policy disabled — first-admission assertion in **both repositories**.
6. Paired header recognition weakened — exact malformed-directive native-finding assertion.

Two stopped attempts are **not hidden or added to the kill count**: first Node spec/TAP reporter mismatch; second F2 additionally hit an unsafe test metadata inspection. Sources were restored/regenerated on both stops. Supervisor approved deterministic explicit TAP reporting, then a test-only defined assertion before metadata inspection. The final remaining-F2–F5 retry has no TypeError/unrelated-failure acceptance and ends restored/hash-verified/normal-green. No product changes during retries. Production remains byte-identical to the accepted F1 baseline; final test hashes include the defensive assertion/formatting. No additional campaign after the approved final retry.

Evidence: `mutations-attempt-2/checkpoint.json` (two accepted F1 results, overall stopped) plus `mutations-final/checkpoint.json` (four accepted remaining mutants/five witnesses, restored-and-green). These are under the MCP `.remediation-831/`. Attempt-2 F2 is explicitly **UNACCEPTED**, not a third kill. Node reporter argv/order is captured (`--test --test-reporter=tap <path>`). The old seven-mutant campaign proves its older source version only. Standard `mutate.mjs` was not run: this retains the previously approved source-only variance, not a false standard-gate PASS.

## Adoption hold / residual risks

**Independent re-review required; no adoption.** Previous read-only reviewer policy/execution checks were UNRUN, not implicitly satisfied by this writer packet. Full repository typechecking remains red. No live installed-4.35/4.36 compiler, LSP, native C ABI/build, Lake closure, or real target compatibility was certified: all relevant process boundaries here are mocked. Existing context mode remains an experimental, explicit host decision, not an execution sandbox or cryptographic binary allowlist.

Existing limitations remain: no markerless LSP root admission; no lock/analyzer bypass; no live Pi config/session reconfiguration or changed Pi lifecycle (existing TLA mapping remains applicable); no automatic builds of imports; no arbitrary command/env API; no global Lean/C includes; no compilation-database synthesis. The CPP recognizer intentionally is not a general preprocessor. Its existing full-content fallback read / logical-string processing is not a bounded-read or performance result; no unrelated performance project was added. Per-check version/prefix probes retain their documented bounded but nonzero latency. Re-review the original CWD/platform/trust ceilings before deployment rather than treating selected green gates as a full platform certificate.
