# tools/vendor Blueprint

## Interface

- `[unicode-policy.mjs:scanUnicode]`, `[unicode-policy.mjs:fixTypographicSubstitutes]`, `[unicode-policy.mjs:stripInvisibleCarriers]`, `[unicode-policy.mjs:DEFAULT_UNICODE_POLICY]`: Vendored Unicode policy scanner and sanitizer checking `TYPOGRAPHIC_SUBSTITUTES`, `EMOJI_BASE_RANGES`, and `INVISIBLE_CARRIER_RANGES`.
- `[unicode-policy.provenance.json]`, `[unicode-policy.source.txt]`, `[UNICODE-ENGINE-LICENSE.txt]`: Provenance and license metadata for the vendored engine.

## Invariants

- `unicode-policy.mjs` must match the pinned provenance recorded in `unicode-policy.provenance.json`.
- Scanning must bound findings per file (`MAX_FINDINGS_PER_FILE = 200`).

## Side Effects

- None when invoked in scan mode (`scanUnicode`); `fixTypographicSubstitutes` and `stripInvisibleCarriers` return transformed strings without mutating disk directly.

## Verification

- `node tools/check-unicode.mjs`
