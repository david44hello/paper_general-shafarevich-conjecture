# What to Read — Guide to `GeneralShafarevich`

This document is a concise reader's guide to the Lean 4 formalization of the 10 statement-locked headline declarations accompanying Dave Goel, *Shafarevich's Conjecture Holds for Canonically Polarized Varieties, Calabi-Yau Manifolds, and Non-Quadric Complete Intersections* (`v1.02`, December 2026).

---

## 1. Where to Start

1. **`lean/GeneralShafarevich/Core.lean`** — Read this first. It defines every concrete algebraic and combinatorial object used in Targets 1–6 together with the four explicit typed interface records (`CanonicallyPolarizedModuliSystem`, `PolarizedMinimalModelsSystem`, `CompleteIntersectionAndPeriodSystem`, `FoundationalMechanismsSystem`) used in Targets 7–10.
2. **`comparator/Challenge.lean`** — Contains the exact, self-contained statements of all 10 headline declarations in one file (with 10 intentional `sorry` placeholder bodies); Lake Comparator verifies that the **declaration types** in `Challenge.lean` are definitionally equal to the corresponding zero-`sorry` declarations in `GeneralShafarevich`.
3. **`lean/CLAIM_MAP.tsv`** — Maps each targeted claim of the paper to its Lean declaration, module, and scope notes (read the shorthand summaries in rows 1 and 6 together with the explicit qualifications in Section 3 below).

---

## 2. Concrete Definitions (`Core.lean`)

- **Theorem 1.5 non-normal plane-cubic counterexample objects (Section 6.4):**
  - `ZHalf`: `ℤ[1/2]`, realized concretely as `Subring.closure ({(1 / 2 : ℚ)} : Set ℚ)`.
  - `CounterexNormRing`: the normalization `B = ℤ[1/2, s, t]` (denoted `Ã` in `v1.02`), realized as `MvPolynomial (Fin 2) ZHalf` with `sVar = MvPolynomial.X 0` and `tVar = MvPolynomial.X 1`.
  - `counterexSubring`: the non-normal subalgebra `A = ℤ[1/2, s, 3t, t^2, t^3] ⊂ B`, defined via `Algebra.adjoin ZHalf {sVar, 3 * tVar, tVar ^ 2, tVar ^ 3}`.
  - `cubicF`: `y^2 z - x^3 + x z^2` in `MvPolynomial (Fin 3) CounterexNormRing`; `unipotentMatrix i` (`U_i`), `unipotentMatrixInv i` (`U_i^{-1}`), and `cubicFi i` (`F(x + t s^i y, y + t s^i z, z)`).
  - `ReductionRing`: `DualNumber (Polynomial (ZMod 3))` (`𝔽_3[s][ε]/(ε^2)`), `zHalfToZMod3 : ZHalf →+* ZMod 3` (verified well-defined via `zHalf_den_zmod3_ne_zero`), and `piR : CounterexNormRing →+* ReductionRing`.
  - `ellDerivation` (`D(P) = (∂P/∂x) y + ∂P/∂y` on `MvPolynomial (Fin 2) (ZMod 3)`), `affineCubicF3` (`y^2 - x^3 + x`), and `ProjectiveCubicSmooth k`.
- **Complete intersections & graded algebras (Section 6.2):**
  - `CompleteIntersectionType` (`degrees : List ℕ`, `dim : ℕ`), `IsNonQuadricCI`, `IsCubicSurface` (`(3; 2)`), `IsTwoQuadrics` (`(2, 2; n)` with `1 ≤ n`), `BenoistUnramified` (combinatorial predicate expressing the numerical exception conditions `(3; 1) → inv3` and `(2, 2; n)` odd `→ inv2`), and `DegOneGradedAlgebra K R`.

---

## 3. Declaration-by-Declaration Walkthrough

### Unconditional Algebraic, Arithmetic, and Combinatorial Engines (Targets 1–6)

1. **`thm5_nonnormal_plane_cubic_counterexample` (`NonNormalCounterexample.lean`) — Unconditional.**
   Proves the concrete algebraic and dual-number core of Theorem 1.5 (Section 6.4):
   - `tVar ∉ counterexSubring`, while `3 * tVar, tVar ^ 2, tVar ^ 3 ∈ counterexSubring`, every `x : CounterexNormRing` decomposes as `a + b * tVar` (`a, b ∈ counterexSubring`), and `IsIntegral counterexSubring x`;
   - Exact polynomial expansion of `cubicFi i` and membership `(cubicFi i).coeff m ∈ counterexSubring` for every monomial `m`;
   - `(unipotentMatrix i).det = 1`, explicit left and right inverse `unipotentMatrixInv i`, and `ProjectiveCubicSmooth k` over every field `k` with `(2 : k) ≠ 0`;
   - `piR` kills the `ε`-component of every `a ∈ counterexSubring` while `piR tVar = DualNumber.eps` (`(piR tVar).snd = 1`);
   - `ellDerivation` is a nonzero `𝔽_3`-derivation on `𝔽_3[x, y]` (`D(x) = y`, `D(y) = 1`) annihilating `affineCubicF3`;
   - First-order degree comparison: for `c ≠ 0` in `ZMod 3`, `X^i * C c = X^j → i = j`; and for any `ZMod 3`-module `V` and **nonzero** `v, w : V`, `X^i ⊗ₜ v = X^j ⊗ₜ w → i = j`.
   - *Scope note:* The geometric constancy of `Aut(E_B/B)`, extension of `D` across infinity, and reduction of abstract `A`-scheme isomorphisms to the first-order equation remain in the paper.

2. **`sec5_1_newton_power_sum_trace_engine` (`NewtonPowerSumTrace.lean`) — Unconditional.**
   Proves the characteristic-zero algebraic core of Theorem 5.1 (Section 5.1):
   - For any characteristic-zero field `K` and `u : Fin d → K`, vanishing of all power sums `∑_k (u k)^j = 0` (`1 ≤ j ≤ d`) forces `u k = 0` for all `k` (equivalently, any nonzero sheet value produces a nonzero power-sum trace for some `1 ≤ j ≤ d`);
   - Over any integrally closed domain `R`, any rational `a`-th root (`1 ≤ a`) of `r ∈ R` lies in `R`, and for every `M ≥ 1` there is a maximal divisor `a ∣ M` with `s^a = r` admitting no nontrivial further root dividing `M / a` in `FractionRing R`.

3. **`sec5_2_cross_product_interpolation_and_descent` (`CurveInterpolationAndDescent.lean`) — Unconditional.**
   Proves the algebraic/combinatorial core of Theorem 5.2 (Section 5.2):
   - *Polynomial instance:* Over any field `K`, two degree-`≤ d` polynomial tuples `f, g : Fin (N + 1) → Polynomial K` satisfying `f_i(s_m) g_j(s_m) = f_j(s_m) g_i(s_m)` at `2d + 1` distinct points satisfy `f_i * g_j = f_j * g_i` identically (the paper's general smooth projective curve case applies the same `2d + 1`-zero argument to global sections of `f^* O(1) ⊗ g^* O(1)`);
   - Abstract transcendence-degree persistence induction over `e : ℕ`;
   - Finite-unramified descent combinatorics (`α` injects into `Σ b : β, D b`).

4. **`sec6_2_macaulay_griffiths_infinitesimal_torelli` (`InfinitesimalTorelli.lean`) — Unconditional.**
   Proves the degree window and graded-algebra multiplication-injectivity implication used in Lemma 6.1 (with the Jacobian-ring and Griffiths residue identifications remaining in the paper) together with the combinatorial and normalized-point steps of Section 6.2:
   - Exact Macaulay–Griffiths degree-window existence: for every `n ≥ 1, d ≥ 3, (d, n) ≠ (3, 2)`, there exists `q < n` with `n + 2 ≤ (q + 1) d ≤ (n + 2)(d - 1) - d`;
   - Multiplication injectivity in any `DegOneGradedAlgebra K R` with nondegenerate pairing `R_d × R_{N - d} → R_N` whenever `a + d ≤ N`;
   - Exhaustive 3-case numerical classification of non-quadric complete intersection types (`IsCubicSurface`, `IsTwoQuadrics`, or remaining types) and the combinatorial check of `BenoistUnramified` (Benoist's geometric theorem `[Ben13, Thm. 1.6]` is a cited interface input in Target 9);
   - Normalized-point implications: taking normalized `PGL_3` 6-tuples `{(1:0:0), (0:1:0), (0:0:1), (1:1:1), (a_1:b_1:1), (a_2:b_2:1)}` as input, non-collinearity (`Matrix.det ≠ 0` on every ordered triple) forces `a_1, b_1, a_2, b_2 ∉ {0, 1}` and `a_1 ≠ b_1, a_2 ≠ b_2`; and taking normalized injective `PGL_2` `(3 + n)`-tuples on `Option K` with first three entries `some 0, some 1, none` as input forces each remaining entry to lie in `some '' (K \ {0, 1})`.

5. **`sec3_stacky_vojta_cancellation_and_wild_ramification` (`StackyVojtaEngine.lean`) — Unconditional.**
   Proves the arithmetic and real-inequality steps of Sections 3, 4.2, and 6.3:
   - Truncated counting comparison Eq. (3.6);
   - Local and global wild-ramification discriminant bound Eq. (3.10) with explicit `C_{S_0, D_π} = ∑_{p ∈ P} (1 + log_p D_π) log p`;
   - Riemann–Hurwitz `h_R` cancellation (Eqs. (3.1)–(3.2));
   - Kodaira–Vojta half-tolerance algebraic step (Eqs. (4.3)–(4.4)) and Noetherian height-bound combination under `d(F) ≥ 0, C_1 ≥ 0, C_2 ≥ 0` (handling arbitrary, possibly negative coarse heights).

6. **`sec5_3_torus_nonruled_and_picard_twist_engine` (`MixedCharAndPicardEngine.lean`) — Unconditional.**
   Proves the algebraic/combinatorial steps underlying Section 1, Lemma 4.2, Proposition 5.3, and Proposition 2.1(iii):
   - Index equality `i = j` given the infinite-order group relation `((i - j) * (m * hm)) • M = 0` (`1 ≤ m, hm`) in an abelian group (the geometric `Pic(A)` determinant construction stays in the paper);
   - Countability given an injection into a countable type (the geometric `NS(X_0)` pushforward construction of Lemma 4.2 stays in the paper);
   - Finite termination of strictly decreasing nonnegative Jacobian orders and vanishing torus dimension: assuming `∀ i ∈ I, 1 ≤ r i`, `∑_{i ∈ I} (r i - 1) = 0 ⟹ ∀ i ∈ I, r i = 1` (Proposition 5.3);
   - Existence of a single common positive multiple over finitely many strata and finiteness of `{ v : ℕ | 1 ≤ v ∧ (v : ℝ) ≤ V }` (Proposition 2.1(iii)).

### Typed-Interface Deductions with `Nonempty` Consistency Witnesses (Targets 7–10)

7. **`thm1_canonically_polarized_shafarevich` (`CanonicallyPolarizedShafarevich.lean`).**
   Derives Theorem 1.1(a)(i)–(iii) and Theorem 1.1(b) from `CanonicallyPolarizedModuliSystem` (and proves `Nonempty CanonicallyPolarizedModuliSystem`):
   - Derives `K`-finiteness as a finite union over coarse points (`hCoarse_finite`) of finite **represented** coarse fibers (`hCoarseFiber_finite`, intersected with `Set.range genFiber`);
   - Derives normal `A`-finiteness via the paper's normal-base finite-Isom injectivity (`hNormal_inj`), and non-normal unramified `A`-finiteness via the strict-Henselian descent bridge (`DescentData`, `descentDatum`, `hDescent_inj`);
   - Derives bounded-volume finiteness (Theorem 1.1(b)) by combining finiteness of positive integer volumes `1 ≤ v ≤ V` with `[HMX18]` finiteness of occurring canonical Hilbert polynomials (`hHMX_finite`).
   - *Scope note:* Uniform prime exclusion depending only on `h` or `(n, V)` remains in the paper.

8. **`thm2_polarized_minimal_models_shafarevich` (`MinimalModelsShafarevich.lean`).**
   Derives Theorem 1.2(i)–(iii) (including finiteness of unpolarized smooth proper `A`-schemes via `forgetPol`, unramified polarized `Aut` / fiberwise `H^0(T) = 0`, and strict Calabi–Yau / hyperkähler specialization) from `PolarizedMinimalModelsSystem` (and proves `Nonempty PolarizedMinimalModelsSystem`).
   - *Scope note:* Uniform prime exclusion depending only on `h` remains in the paper.

9. **`thm3_complete_intersections_period_maps_and_heights` (`CompleteIntersectionsAndPeriods.lean`).**
   Derives Theorem 1.3(ii), Theorem 1.3(i) (all non-quadric complete intersection types `T` via the 3-case trichotomy and cited Benoist unramifiedness), and Theorem 1.3(iii) (finite-component **aggregation** of the supplied per-component linear height bounds `hComp_bound` under `0 ≤ rootDisc x`, handling possibly negative heights) from `CompleteIntersectionAndPeriodSystem` (and proves `Nonempty CompleteIntersectionAndPeriodSystem`).
   - *Scope note:* When `CompIdx s` is a singleton, `hComp_bound` already carries the per-component inequality as input; Target 9 part (iii) verifies the finite-component aggregation step.

10. **`thm4_foundational_mechanisms_and_prop53` (`FoundationalMechanisms.lean`).**
    Proves the four explicit algebraic/combinatorial bridges of Theorem 1.4 and Proposition 5.3 from `FoundationalMechanismsSystem` (and proves `Nonempty FoundationalMechanismsSystem`):
    - (a) Stacky Truncated Vojta `h_R`-cancellation bridge deriving Eqs. (3.1)–(3.2) from `hSchemeVojta`, `hRH`, `hHB`, `hTate`, `hCounting`, `hIntegral_zero`;
    - (b) Newton power-sum trace nonvanishing bridge (using an unconditional complex power-sum vanishing proof) deriving `logCanonicalBig F` via `hTrace_imp_big` (noting `v1.02` Theorem 5.1 assumes global quotient stacks);
    - (c) Transcendence-degree persistence induction bridge deriving finiteness across all `e : ℕ` from `hBase_finite` and `hInterp_inj`;
    - (d) Finite-strata common-multiple aggregation bridge deriving uniform `m, N ≥ 1` (covering both positive characteristic `p ∤ N` and characteristic zero `0 ∤ N`) from `hStrata_cover`.

---

## 4. Explicit Disclosure of Typed Interface Boundaries

| Record | Role in Paper | What Is Supplied vs. Proved in Lean |
|---|---|---|
| `CanonicallyPolarizedModuliSystem` | Thm. 1.1, Prop. 2.1 | Packages coarse moduli finiteness, represented coarse-fiber finiteness (`[JL20]` via normal dense localization), normal-base finite-Isom injectivity (`[MM64]` deduction), strict-Henselian descent data, and `[HMX18]` finiteness of occurring canonical Hilbert polynomials. Lean derives `K`-finiteness, normal & unramified non-normal `A`-finiteness, and bounded-volume finiteness, plus `Nonempty`. |
| `PolarizedMinimalModelsSystem` | Thm. 1.2, Prop. 2.2 | Packages coarse & represented-fiber finiteness for admissible polarized minimal models, normal-base injectivity, strict-Henselian descent data, `H^0(T) = 0 →` unramified polarized `Aut`, and CY/HK fiberwise semiampleness & generic vanishing. Lean derives Theorem 1.2(i)–(iii), unpolarized scheme finiteness, and CY/HK specialization, plus `Nonempty`. |
| `CompleteIntersectionAndPeriodSystem` | Thm. 1.3, Sec. 6 | Packages Section 6.1 period-map arithmetic hyperbolicity (`[BC20]`, `[OAI-V]`, `[JL20]`), `[Ben13]` finite/unramified diagonal, the 3 complete-intersection inputs (`[JL17a]`/`[BBT23]`, cubic surfaces, pairs of quadrics), strict-Henselian descent data, and per-component height bounds `hComp_bound`. Lean derives Theorem 1.3(i)–(iii) (combining the 3-case trichotomy, descent, and finite-component height aggregation under `d(F) ≥ 0`), plus `Nonempty`. |
| `FoundationalMechanismsSystem` | Thm. 1.4, Prop. 5.3 bridges | Packages the scheme-level Vojta/RH/Tate/counting inputs, the `hTrace_imp_big` bigness bridge (Theorem 5.1), the `hBase_finite`/`hInterp_inj` specialization bridge (Theorem 5.2), and the finite-strata `hStrata_cover` bridge (Proposition 5.3). Lean derives Eqs. (3.1)–(3.2), `logCanonicalBig`, all-`e` persistence, and uniform `m, N ≥ 1`, plus `Nonempty`. |

The four typed records are carried as explicit theorem hypotheses (never Lean axioms) and each is proved `Nonempty` by a trivial consistency witness. The full moduli-stack, Hodge-theoretic, Vojta, Viehweg, and MMP geometric constructions remain in the paper.
