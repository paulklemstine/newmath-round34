# newmath — Round 34 snapshot (under 100 MB)

This repository is a standalone, <100 MB importable snapshot of **Round 34** of the
`newmath` research program.

- Source repository: https://github.com/paulklemstine/newmath
- Source commit packaged: `a3d85c2a6ce42007e2d9b891b44905bbeca191af`
- Branch in this repository: `round34`
- Zip archive: https://github.com/paulklemstine/newmath-round34/archive/refs/heads/round34.zip

## Contents

- `round34/` — Round 34 directive (`directive.md`), synthesis (`SUMMARY.md`), baseline audit,
  Lean Track 1 report, genus-4 Schottky/genus-3 Miyawaki report, 24D Leech MacWilliams LP
  report, Faure RMT/affine report, 2D Cavity-QED/Kubo report, and Lean build/axiom logs.
- `experiments/` — all Round-34 scripts, outputs, and JSON datasets, including:
  - `pythagorean_zeta_round34_genus34_schottky.py`, `output_round34_genus34_schottky.txt`
  - `pythagorean_zeta_round34_leech_macwilliams.py`, `output_round34_leech_macwilliams.txt`
  - `pythagorean_zeta_round34_faure_rmt.py`, `output_round34_faure_rmt.txt`,
    `round34_faure_rmt.json`
  - `round34_cavity_qed_2d_ldos.py`, `output_round34_cavity_qed_2d_ldos.txt`,
    `round34_cavity_qed_2d_ldos.json`
  - `round34_baseline_audit.py`, `output_round34_baseline_audit.txt`,
    `round34_baseline_audit.json`
  - `round34_audit.py`, `output_round34_audit.txt` (**72/72 PASS**)
- `lean/berggren-zeta/` — full Lean source including `BrandtHeckeCommutativity.lean` and
  `Gegenbauer24DTower.lean` (24 modules total).
- `lean/prove2me-bridge/` — full Lean source including `AffineCoboundaryInvariance.lean`
  (13 modules total).
- `ERRATA.md` (§17), `paper/round34-addendum.md`, and the updated repository `README.md`.
- Lean build artifacts (`.lake/`) are omitted; build with Mathlib available using each
  project's `lakefile.toml`.

## Verification summary

- `experiments/round34_audit.py`: **72/72 PASS**
- `lean/berggren-zeta`: `lake build` exit 0 (8051 jobs); `scripts/check_axioms.lean` exit 0,
  standard axioms only.
- `lean/prove2me-bridge`: `lake build` exit 0 (8732 jobs); `scripts/check_axioms.lean` exit 0,
  standard axioms only.
