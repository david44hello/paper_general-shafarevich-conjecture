# Comparator Verification — `GeneralShafarevich`

This directory contains the frozen theorem-statement challenge file (`Challenge.lean`), comparator specification (`comparator.json`), and comparator Lakefile (`lakefile.toml`) for `GeneralShafarevich`.

## Contents

- `Challenge.lean` — Exact frozen statements of all 10 headline declarations (`GeneralShafarevich.*`), importing `GeneralShafarevich.Core`.
- `comparator.json` — Lists all 10 verified theorem names and restricts permitted axioms to `["propext", "Classical.choice", "Quot.sound"]`.
- `lakefile.toml` — Builds both `GeneralShafarevich` and `Challenge` under package name `general_shafarevich_conjecture` against Mathlib `v4.35.0`.

All three files are covered by `lean/FROZEN_STATEMENTS_SHA256SUMS`.

## Intentional `Challenge.lean` Placeholders

`Challenge.lean` contains exactly **10 intentional `sorry` placeholders** — one for each frozen theorem statement checked by `comparator.json`:

1. `GeneralShafarevich.thm5_nonnormal_plane_cubic_counterexample`
2. `GeneralShafarevich.sec5_1_newton_power_sum_trace_engine`
3. `GeneralShafarevich.sec5_2_cross_product_interpolation_and_descent`
4. `GeneralShafarevich.sec6_2_macaulay_griffiths_infinitesimal_torelli`
5. `GeneralShafarevich.sec3_stacky_vojta_cancellation_and_wild_ramification`
6. `GeneralShafarevich.sec5_3_torus_nonruled_and_picard_twist_engine`
7. `GeneralShafarevich.thm1_canonically_polarized_shafarevich`
8. `GeneralShafarevich.thm2_polarized_minimal_models_shafarevich`
9. `GeneralShafarevich.thm3_complete_intersections_period_maps_and_heights`
10. `GeneralShafarevich.thm4_foundational_mechanisms_and_prop53`

These placeholders exist solely in `Challenge.lean` as frozen statement templates. The solution library (`lean/GeneralShafarevich/**`) contains zero `sorry`s. Lake Comparator checks that each solution proves the corresponding Challenge statement with a definitionally equal type and only the permitted standard axioms.

## Running Comparator (Clean Staged Workspace)

Run the following commands from the repository root to stage a clean combined workspace in a temporary directory (copying only the `lean/` sources without `.lake`, then overlaying `comparator/`), leaving the repository checkout untouched:

```bash
STAGE="$(mktemp -d)"
cp -a lean/GeneralShafarevich lean/GeneralShafarevich.lean lean/lean-toolchain lean/lake-manifest.json "$STAGE/"
cp -a comparator/Challenge.lean comparator/comparator.json comparator/lakefile.toml "$STAGE/"
(
  cd "$STAGE"
  lake build Challenge GeneralShafarevich
  lake --no-cache comparator --config=comparator.json
)
```

All 10 headline theorems must pass with zero custom axioms.
