# `lean/` — `GeneralShafarevich` Lean 4.35.0 Package

This directory contains the Lean 4 (`leanprover/lean4:v4.35.0`) formalization of the 10 statement-locked headline declarations accompanying Dave Goel, *Shafarevich's Conjecture Holds for Canonically Polarized Varieties, Calabi-Yau Manifolds, and Non-Quadric Complete Intersections* (`v1.02`, December 2026).

- **Package name:** `general_shafarevich_conjecture`
- **Library root:** `GeneralShafarevich` (`GeneralShafarevich.lean`)
- **Toolchain:** `leanprover/lean4:v4.35.0` (`lean-toolchain`)
- **Dependency:** `mathlib4` pinned at `v4.35.0` (`lakefile.toml`, `lake-manifest.json`)
- **Strict options:** `autoImplicit = false`, `relaxedAutoImplicit = false`

---

## Module Architecture

| Module | Role |
|---|---|
| `GeneralShafarevich/Core.lean` | Frozen concrete definitions (`ZHalf`, `CounterexNormRing`, `sVar`, `tVar`, `counterexSubring`, `cubicF`, `unipotentMatrix`, `unipotentMatrixInv`, `cubicFi`, `ReductionRing`, `zHalfToZMod3`, `piR`, `ellDerivation`, `affineCubicF3`, `ProjectiveCubicSmooth`, `CompleteIntersectionType`, `IsNonQuadricCI`, `IsCubicSurface`, `IsTwoQuadrics`, `BenoistUnramified`, `DegOneGradedAlgebra`) + four typed interfaces (`CanonicallyPolarizedModuliSystem`, `PolarizedMinimalModelsSystem`, `CompleteIntersectionAndPeriodSystem`, `FoundationalMechanismsSystem`) |
| `GeneralShafarevich/NonNormalCounterexample.lean` | Unconditional algebraic & dual-number obstruction of Theorem 1.5 (`thm5_nonnormal_plane_cubic_counterexample`) |
| `GeneralShafarevich/NewtonPowerSumTrace.lean` | Unconditional characteristic-zero Newton power-sum vanishing & maximal-root extraction (`sec5_1_newton_power_sum_trace_engine`) |
| `GeneralShafarevich/CurveInterpolationAndDescent.lean` | Unconditional polynomial `2d + 1` cross-product interpolation, persistence induction & descent combinatorics (`sec5_2_cross_product_interpolation_and_descent`) |
| `GeneralShafarevich/InfinitesimalTorelli.lean` | Unconditional Macaulay–Griffiths degree window, graded Gorenstein injectivity, numerical CI classification, and `PGL_3`/`PGL_2` normalizations (`sec6_2_macaulay_griffiths_infinitesimal_torelli`) |
| `GeneralShafarevich/StackyVojtaEngine.lean` | Unconditional truncated counting comparison, wild-ramification bound Eq. (3.10), `h_R` cancellation, Kodaira–Vojta algebraic step, and height-bound combination (`sec3_stacky_vojta_cancellation_and_wild_ramification`) |
| `GeneralShafarevich/MixedCharAndPicardEngine.lean` | Unconditional group-relation index equality, countability via injection, Jacobian-order blowup termination, zero-torus forcing `r_i = 1`, common-multiple exponent, and finite integer volumes (`sec5_3_torus_nonruled_and_picard_twist_engine`) |
| `GeneralShafarevich/CanonicallyPolarizedShafarevich.lean` | Theorem 1.1(a)–(b) deduction + `Nonempty CanonicallyPolarizedModuliSystem` witness (`thm1_canonically_polarized_shafarevich`) |
| `GeneralShafarevich/MinimalModelsShafarevich.lean` | Theorem 1.2(i)–(iii) + CY/HK specialization + `Nonempty PolarizedMinimalModelsSystem` witness (`thm2_polarized_minimal_models_shafarevich`) |
| `GeneralShafarevich/CompleteIntersectionsAndPeriods.lean` | Theorem 1.3(i)–(iii) deduction & component height aggregation + `Nonempty CompleteIntersectionAndPeriodSystem` witness (`thm3_complete_intersections_period_maps_and_heights`) |
| `GeneralShafarevich/FoundationalMechanisms.lean` | Theorem 1.4(a)–(d) & Proposition 5.3 algebraic/combinatorial bridges + `Nonempty FoundationalMechanismsSystem` witness (`thm4_foundational_mechanisms_and_prop53`) |
| `GeneralShafarevich.lean` | Root umbrella module re-exporting `Core` and all 10 proof modules |
| `PrintAxioms.lean` | Axiom-audit script printing axioms of all 10 headline declarations |

---

## Building and Checking

### 1. Check the Statement Lock

From the repository root:

```bash
sha256sum -c lean/FROZEN_STATEMENTS_SHA256SUMS
```

All 6 locked files (`Core.lean`, `Challenge.lean`, `comparator.json`, `CLAIM_MAP.tsv`, `lean/lakefile.toml`, `comparator/lakefile.toml`) must report `OK`.

### 2. Fetch Mathlib Cache (if starting from a fresh checkout) and Build

```bash
cd lean
lake exe cache get   # optional: downloads prebuilt Mathlib v4.35.0 oleans
lake build GeneralShafarevich
```

Expected result: clean build with `0` errors and `0` warnings.

### 3. Axiom Audit (`PrintAxioms.lean`)

```bash
lake env lean PrintAxioms.lean
```

Expected output: every one of the 10 headline declarations prints only `[propext, Classical.choice, Quot.sound]`, with no `sorryAx` and no custom axioms.

### 4. External Kernel Replay (`leanchecker`)

```bash
lake env leanchecker --verbose GeneralShafarevich
```

Expected result: all 12 library modules (`GeneralShafarevich.Core`, the 10 proof modules, and `GeneralShafarevich`) pass external kernel replay with exit code `0`.

*Resource note:* On Lean `v4.35.0` + Mathlib `v4.35.0`, a clean `lake build GeneralShafarevich` peaks at roughly `3.1 GiB` RSS (`3,079,760 KiB`), whereas 2-thread `lake env leanchecker --verbose GeneralShafarevich` peaks at roughly `9.34 GiB` RSS (`9,795,972 KiB`); allow at least `10 GiB` of available memory when running external kernel replay on a fresh machine.

### 5. Source `sorry` / `axiom` Hygiene Check

```bash
grep -rn "\bsorry\b\|\baxiom\b" GeneralShafarevich.lean GeneralShafarevich/ PrintAxioms.lean
```

Expected result: zero code occurrences.
