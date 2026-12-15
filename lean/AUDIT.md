# Formalization Audit — `GeneralShafarevich` (`v1.02`)

Machine-verified audit of the **10 statement-locked headline declarations** accompanying Dave Goel, *Shafarevich's Conjecture Holds for Canonically Polarized Varieties, Calabi-Yau Manifolds, and Non-Quadric Complete Intersections* (`v1.02`, December 2026), in Lean 4 (`leanprover/lean4:v4.35.0`, Mathlib `v4.35.0`, `module` mode).

## Verification Summary

- **Library build (`lake build GeneralShafarevich`):** `9059/9059` jobs passed; **0 errors**, **0 warnings**, **0 `sorry`**, **0 `admit`**, **0 `native_decide`**, **0 custom axioms**, **0 `set_option`**, **0 custom `instance`**.
- **Axiom check (`lake env lean PrintAxioms.lean`):** All **10/10** headline declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
- **Kernel replay (`lake env leanchecker --verbose GeneralShafarevich`):** All **12/12** library modules (`GeneralShafarevich`, `GeneralShafarevich.Core`, and all 10 proof modules) replayed and accepted.
- **Statement comparator (`lake --no-cache comparator --config=comparator.json`):** `Lean default kernel accepts the solution` — `Your solution is okay!` across all **10/10** declarations in `comparator/Challenge.lean`.
- **Frozen statement manifest (`sha256sum -c lean/FROZEN_STATEMENTS_SHA256SUMS`):** `6/6 OK` (manifest SHA-256 `677acc45fba1df2519f3c459add0318e10e9500ab9593e966cea31030ab7914c`).

## Headline Declarations (10/10 Verified)

| # | Paper Target | Lean Declaration | Module | Lines | Status | Axioms |
|---:|---|---|---|---:|---|---|
| 1 | Thm. 1.5 algebraic & dual-number obstruction / Sec. 6.4 | `GeneralShafarevich.thm5_nonnormal_plane_cubic_counterexample` | `lean/GeneralShafarevich/NonNormalCounterexample.lean` | 390 | `PROVED` (unconditional) | `[propext, Classical.choice, Quot.sound]` |
| 2 | Thm. 5.1 core / Sec. 5.1 | `GeneralShafarevich.sec5_1_newton_power_sum_trace_engine` | `lean/GeneralShafarevich/NewtonPowerSumTrace.lean` | 223 | `PROVED` (unconditional) | `[propext, Classical.choice, Quot.sound]` |
| 3 | Thm. 5.2 core / Sec. 5.2 | `GeneralShafarevich.sec5_2_cross_product_interpolation_and_descent` | `lean/GeneralShafarevich/CurveInterpolationAndDescent.lean` | 100 | `PROVED` (unconditional) | `[propext, Classical.choice, Quot.sound]` |
| 4 | Lem. 6.1 & Sec. 6.2 | `GeneralShafarevich.sec6_2_macaulay_griffiths_infinitesimal_torelli` | `lean/GeneralShafarevich/InfinitesimalTorelli.lean` | 200 | `PROVED` (unconditional) | `[propext, Classical.choice, Quot.sound]` |
| 5 | Thm. 3.1 & Thm. 4.4 / Secs. 3, 4.2, 6.3 | `GeneralShafarevich.sec3_stacky_vojta_cancellation_and_wild_ramification` | `lean/GeneralShafarevich/StackyVojtaEngine.lean` | 230 | `PROVED` (unconditional) | `[propext, Classical.choice, Quot.sound]` |
| 6 | Sec. 1, Lem. 4.2, Prop. 5.3, Prop. 2.1(iii) | `GeneralShafarevich.sec5_3_torus_nonruled_and_picard_twist_engine` | `lean/GeneralShafarevich/MixedCharAndPicardEngine.lean` | 85 | `PROVED` (unconditional) | `[propext, Classical.choice, Quot.sound]` |
| 7 | Thm. 1.1(a)–(b), Prop. 2.1 | `GeneralShafarevich.thm1_canonically_polarized_shafarevich` | `lean/GeneralShafarevich/CanonicallyPolarizedShafarevich.lean` | 135 | `PROVED GIVEN` `CanonicallyPolarizedModuliSystem` (+ `Nonempty` witness) | `[propext, Classical.choice, Quot.sound]` |
| 8 | Thm. 1.2(i)–(iii), Prop. 2.2 | `GeneralShafarevich.thm2_polarized_minimal_models_shafarevich` | `lean/GeneralShafarevich/MinimalModelsShafarevich.lean` | 159 | `PROVED GIVEN` `PolarizedMinimalModelsSystem` (+ `Nonempty` witness) | `[propext, Classical.choice, Quot.sound]` |
| 9 | Thm. 1.3(i)–(iii) / Sec. 6 | `GeneralShafarevich.thm3_complete_intersections_period_maps_and_heights` | `lean/GeneralShafarevich/CompleteIntersectionsAndPeriods.lean` | 171 | `PROVED GIVEN` `CompleteIntersectionAndPeriodSystem` (+ `Nonempty` witness) | `[propext, Classical.choice, Quot.sound]` |
| 10 | Thm. 1.4(a)–(d) & Prop. 5.3 bridges / Secs. 3–5 | `GeneralShafarevich.thm4_foundational_mechanisms_and_prop53` | `lean/GeneralShafarevich/FoundationalMechanisms.lean` | 259 | `PROVED GIVEN` `FoundationalMechanismsSystem` (+ `Nonempty` witness) | `[propext, Classical.choice, Quot.sound]` |

Shared definitions and typed interfaces live in `lean/GeneralShafarevich/Core.lean` (596 lines); the root importer is `lean/GeneralShafarevich.lean` (14 lines). Total solution library size: **2,562 lines** across 12 Lean files (`lean/PrintAxioms.lean`: 15 lines; `comparator/Challenge.lean`: 405 lines with exactly 10 intentional statement-template `sorry`s; total across all 14 `.lean` files: **2,982 lines**).

## Exact `#print axioms` Output

```text
'GeneralShafarevich.thm5_nonnormal_plane_cubic_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'GeneralShafarevich.sec5_1_newton_power_sum_trace_engine' depends on axioms: [propext, Classical.choice, Quot.sound]
'GeneralShafarevich.sec5_2_cross_product_interpolation_and_descent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'GeneralShafarevich.sec6_2_macaulay_griffiths_infinitesimal_torelli' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'GeneralShafarevich.sec3_stacky_vojta_cancellation_and_wild_ramification' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'GeneralShafarevich.sec5_3_torus_nonruled_and_picard_twist_engine' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'GeneralShafarevich.thm1_canonically_polarized_shafarevich' depends on axioms: [propext, Classical.choice, Quot.sound]
'GeneralShafarevich.thm2_polarized_minimal_models_shafarevich' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'GeneralShafarevich.thm3_complete_intersections_period_maps_and_heights' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'GeneralShafarevich.thm4_foundational_mechanisms_and_prop53' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Exact `leanchecker --verbose GeneralShafarevich` Output

```text
replaying GeneralShafarevich.NonNormalCounterexample
replaying GeneralShafarevich.MinimalModelsShafarevich
replaying GeneralShafarevich.Core
replaying GeneralShafarevich.InfinitesimalTorelli
replaying GeneralShafarevich.MixedCharAndPicardEngine
replaying GeneralShafarevich.FoundationalMechanisms
replaying GeneralShafarevich.NewtonPowerSumTrace
replaying GeneralShafarevich.CompleteIntersectionsAndPeriods
replaying GeneralShafarevich.CurveInterpolationAndDescent
replaying GeneralShafarevich.CanonicallyPolarizedShafarevich
replaying GeneralShafarevich.StackyVojtaEngine
replaying GeneralShafarevich
```

## Exact Lake Comparator Verdict

```text
Running Lean default kernel on solution
Lean default kernel accepts the solution
Your solution is okay!
```

## Frozen Statement SHA-256 Digests (`lean/FROZEN_STATEMENTS_SHA256SUMS`)

```text
f23b60d3e0286c789e67de7fa90adcf6cb9124c7d1a0b784bfd0b7817bfa4284  lean/GeneralShafarevich/Core.lean
fa5f28d125a66b1dd05b8745a9665830e507861af076a4ab017e45cdf08f58c7  comparator/Challenge.lean
664bbcbbfce6f1f91dd6c45ce317e281b5d96634e6d113e0ad37d9b5ee2bf247  comparator/comparator.json
d6b432007c21c37b05f5880db6ae0367e89bfb25c63c9da83be429bc9a4749ec  lean/CLAIM_MAP.tsv
4cdc61df11930e8d502f0e430cf25578d01398a0012e26bbc142397f414750d0  lean/lakefile.toml
92d32fcd6b325a9c24ccdb5402ad1e18ad03565879165e6f628372c3f4896790  comparator/lakefile.toml
```

For detailed assumption accounting and scope boundaries, see `WHAT_TO_READ.md`, `CLAIM_MAP.tsv`, and `AUDIT_NOTES.md`.
