# Shafarevich's Conjecture Holds for Canonically Polarized Varieties, Calabi–Yau Manifolds, and Non-Quadric Complete Intersections

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**First version:** December 13, 2026

## Abstract

We prove the arithmetic General Shafarevich Conjecture over every finitely generated characteristic-zero integral domain across four general classes: smooth canonically polarized models of fixed Hilbert polynomial (or bounded canonical volume), smooth polarized good minimal models of fixed Hilbert polynomial with discrete Picard scheme and no infinitesimal automorphisms (including all strict Calabi–Yau and hyperkähler manifolds), every smooth non-quadric complete intersection, and arbitrary separated finite-type algebraic stacks with Deligne–Mumford generic fiber and quasi-projective coarse moduli space carrying a polarized integral variation of Hodge structures with quasi-finite period map. Over bounded-degree number fields we establish linear-in-discriminant moduli height bounds, while an explicit plane-cubic family shows that normality and unramified automorphisms cannot both be omitted. Four main ingredients bypass the open Uniformizability Conjecture: stacky truncated Vojta, generic-inertia-free Viehweg hyperbolicity, single-curve persistence, and mixed-characteristic uniform embeddings. To the extent permitted by Lean 4 (Mathlib), selected algebraic, arithmetic, and conditional steps of these results are formalized in Lean 4.

## Preprint Files

- `P_122_v1.08_982104ad.pdf` — Preprint manuscript (v1, 37 pages).
- `P_122_v1.08_349ebc4a.tex` — Complete standalone LaTeX source.
- `CITATION.cff` — Citation metadata (CFF 1.2.0).
- `SHA256SUMS` — SHA-256 checksums for root preprint and metadata files.

---

## Lean 4 Formalization

Formal verification in Lean 4 (`v4.35.0`) + Mathlib (`v4.35.0`) of the **10 statement-locked headline declarations** listed below, accompanying this preprint.

The library (`GeneralShafarevich`, package `general_shafarevich_conjecture`) verifies these **10 headline declarations** with:

- **Zero `sorry`** in the entire proof library `GeneralShafarevich` (the only 10 `sorry`s in the repository are the intentional challenge placeholders in `comparator/Challenge.lean`);
- **Zero custom axioms** — every headline theorem depends solely on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`);
- **Explicit scope and hypothesis accounting** across the 10 listed declarations:
  - **Six unconditional algebraic, arithmetic, and combinatorial engines (Targets 1–6):**
    1. Concrete algebraic and dual-number core of Theorem 1.5 over `A = ℤ[1/2, s, 3t, t^2, t^3]` inside `B = ℤ[1/2, s, t]` (Section 6.4; geometric constancy of `Aut(E_B/B)`, extension of the derivation across infinity, and abstract `A`-scheme reduction remain in the paper);
    2. Characteristic-zero Newton power-sum vanishing and integral-closure maximal-root extraction (Section 5.1);
    3. Polynomial `2d + 1` cross-product interpolation over any field, abstract transcendence-degree persistence induction, and finite-unramified descent combinatorics (Section 5.2; the general smooth projective curve line-bundle case remains in the paper);
    4. Macaulay–Griffiths degree-window existence for all `(d, n) ≠ (3, 2)` (`n ≥ 1, d ≥ 3`) and multiplication injectivity in degree-1-generated Artinian graded Gorenstein algebras used in Lemma 6.1 (with the Jacobian-ring and Griffiths residue identifications remaining in the paper), combinatorial classification of the numerical non-quadric complete-intersection exceptions, and normalized-point `PGL_3`/`PGL_2` implications (Section 6.2);
    5. Truncated counting comparison Eq. (3.6), wild-ramification discriminant bound Eq. (3.10) with explicit `C_{S_0, D_π}`, Riemann–Hurwitz `h_R` cancellation Eqs. (3.1)–(3.2), Kodaira–Vojta half-tolerance step Eqs. (4.3)–(4.4), and Noetherian height-bound combination with `d(F) ≥ 0, C ≥ 0` (Sections 3, 4.2, 6.3);
    6. Infinite-order group-relation index equality (`Pic(A)` twist criterion, Section 1), countability given an injection into a countable group (`NS(X_0)` criterion, Lemma 4.2), Jacobian-order blowup termination and zero-torus-dimension forcing `r_i = 1` for `r_i ≥ 1` (Proposition 5.3), common positive multiple over finitely many strata, and finiteness of positive integer volumes `≤ V` (Proposition 2.1(iii)).
  - **Four typed-interface deductions with explicit `Nonempty` consistency witnesses (Targets 7–10):**
    Derive the scoped finiteness, height-aggregation, and mechanism-bridge conclusions of Theorems 1.1–1.4 and Proposition 5.3 from four transparent typed records (`CanonicallyPolarizedModuliSystem`, `PolarizedMinimalModelsSystem`, `CompleteIntersectionAndPeriodSystem`, `FoundationalMechanismsSystem`) packaging the cited algebraic-geometry and arithmetic-geometry literature (`[OAI-V]`, `[AVA16]`, `[CZ-H/P/K/V]`, `[AT]`, `[ALT]`, `[BCHM]`, `[BBT23]`, `[BC20]`, `[Ben13]`, `[HMX18]`, `[JL17a/20]`, `[JSZ24]`, `[Kol23]`, `[KP17]`, `[LRW]`, `[Mat72]`, `[MM64]`, `[Vie95]`). Uniform prime exclusion in Theorems 1.1–1.2 and the full moduli-stack geometric constructions remain in the paper.

### How to Verify

From the repository root, run the single end-to-end verification command (verifying the 6 statement-locked files, compiling `GeneralShafarevich` with zero errors/warnings, auditing axioms across all 10 headline declarations, and replaying all 12 compiled modules through Lean's external kernel checker):

```bash
sha256sum -c lean/FROZEN_STATEMENTS_SHA256SUMS && (cd lean && lake build GeneralShafarevich && lake env lean PrintAxioms.lean && lake env leanchecker --verbose GeneralShafarevich)
```

**Expected output:**
1. All `6/6` lines from `sha256sum -c lean/FROZEN_STATEMENTS_SHA256SUMS` print `OK`.
2. `lake build GeneralShafarevich` prints `Build completed successfully` with `0` errors and `0` warnings.
3. `lake env lean PrintAxioms.lean` prints only `[propext, Classical.choice, Quot.sound]` for all 10 declarations.
4. `lake env leanchecker --verbose GeneralShafarevich` replays all `12/12` modules (`GeneralShafarevich.Core`, the 10 proof modules, and `GeneralShafarevich`) and exits `0` (see [lean/README.md](lean/README.md) for memory notes on full kernel replay).

For a guided walkthrough of all definitions, theorems, and typed interface boundaries, read [lean/WHAT_TO_READ.md](lean/WHAT_TO_READ.md). To run the staged Lake Comparator check against the frozen `comparator/Challenge.lean`, follow [comparator/README.md](comparator/README.md).

### Repository Layout

| Path | Role |
|---|---|
| `P_122_v1.08_982104ad.pdf` | Preprint manuscript (v1, 37 pages) |
| `P_122_v1.08_349ebc4a.tex` | Complete standalone LaTeX source |
| `lean/` | Main Lean 4.35.0 + Mathlib `v4.35.0` package (`GeneralShafarevich`) |
| `lean/GeneralShafarevich/Core.lean` | Frozen concrete definitions and four typed interfaces |
| `lean/GeneralShafarevich/*.lean` | 10 zero-`sorry` proof modules (one per headline target) |
| `lean/GeneralShafarevich.lean` | Root umbrella module importing `Core` and all 10 proof modules |
| `lean/PrintAxioms.lean` | Standalone `#print axioms` audit script for all 10 headline theorems |
| `lean/CLAIM_MAP.tsv` | Frozen 1-to-1 map from targeted paper claims to Lean declarations |
| `lean/FROZEN_STATEMENTS_SHA256SUMS` | SHA-256 manifest of the 6 statement-locked files |
| `lean/README.md` | Build, axiom-audit, and `leanchecker` instructions |
| `lean/WHAT_TO_READ.md` | Guided tour of the 10 declarations, `Core.lean` symbols, and scope boundaries |
| `lean/AUDIT_NOTES.md` | Statement-lock methodology, scope boundaries (Section 7), and audit protocol |
| `lean/AUDIT.md` | Recorded verification log (`lake build`, `PrintAxioms`, `leanchecker`, `comparator`) |
| `lean/LICENSE` | Apache License 2.0 (for `lean/` and `comparator/`) |
| `comparator/` | Frozen Lake Comparator challenge (`Challenge.lean`, `comparator.json`, `lakefile.toml`) |
| `comparator/README.md` | Instructions for staging and running Lake Comparator |
| `LICENSE` | Dual-scope rights notice (All rights reserved for preprint; Apache-2.0 for Lean) |

### Headline Theorem Map (10 / 10)

| # | Paper Target | Lean Declaration (`GeneralShafarevich.*`) | Module | Hypothesis Scope |
|---:|---|---|---|---|
| 1 | Thm. 1.5 algebraic & dual-number obstruction / Sec. 6.4 | `thm5_nonnormal_plane_cubic_counterexample` | `NonNormalCounterexample.lean` | **Unconditional** |
| 2 | Thm. 5.1 core / Sec. 5.1 | `sec5_1_newton_power_sum_trace_engine` | `NewtonPowerSumTrace.lean` | **Unconditional** |
| 3 | Thm. 5.2 core / Sec. 5.2 | `sec5_2_cross_product_interpolation_and_descent` | `CurveInterpolationAndDescent.lean` | **Unconditional** |
| 4 | Lem. 6.1 & Sec. 6.2 | `sec6_2_macaulay_griffiths_infinitesimal_torelli` | `InfinitesimalTorelli.lean` | **Unconditional** |
| 5 | Thm. 3.1 & Thm. 4.4 / Secs. 3, 4.2, 6.3 | `sec3_stacky_vojta_cancellation_and_wild_ramification` | `StackyVojtaEngine.lean` | **Unconditional** |
| 6 | Sec. 1, Lem. 4.2, Prop. 5.3, Prop. 2.1(iii) | `sec5_3_torus_nonruled_and_picard_twist_engine` | `MixedCharAndPicardEngine.lean` | **Unconditional** |
| 7 | Thm. 1.1(a)–(b), Prop. 2.1 | `thm1_canonically_polarized_shafarevich` | `CanonicallyPolarizedShafarevich.lean` | `CanonicallyPolarizedModuliSystem` (+ `Nonempty` witness) |
| 8 | Thm. 1.2(i)–(iii), Prop. 2.2 | `thm2_polarized_minimal_models_shafarevich` | `MinimalModelsShafarevich.lean` | `PolarizedMinimalModelsSystem` (+ `Nonempty` witness) |
| 9 | Thm. 1.3(i)–(iii) / Sec. 6 | `thm3_complete_intersections_period_maps_and_heights` | `CompleteIntersectionsAndPeriods.lean` | `CompleteIntersectionAndPeriodSystem` (+ `Nonempty` witness) |
| 10 | Thm. 1.4(a)–(d) & Prop. 5.3 bridges / Secs. 3–5 | `thm4_foundational_mechanisms_and_prop53` | `FoundationalMechanisms.lean` | `FoundationalMechanismsSystem` (+ `Nonempty` witness) |

---

## Rights and Licensing

- **Preprint manuscript (`P_122_v1.08_982104ad.pdf`, `P_122_v1.08_349ebc4a.tex`):** All rights reserved. Copyright (c) 2026 Dave Goel.
- **Lean 4 formalization (`lean/`, `comparator/`):** Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0. See [lean/LICENSE](lean/LICENSE).
