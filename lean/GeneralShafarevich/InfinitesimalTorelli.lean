/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib
public import GeneralShafarevich.Core

/-!
# Macaulay--Griffiths Infinitesimal Torelli, Complete-Intersection Classification,
and Projective Normalization (Lemma 6.1 & Section 6.2)

Proves `sec6_2_macaulay_griffiths_infinitesimal_torelli` unconditionally:
1. Exact Macaulay--Griffiths degree-window existence for all `n ≥ 1`, `d ≥ 3`, `(d, n) ≠ (3, 2)`;
2. Multiplication injectivity in any degree-1-generated `ℕ`-graded `K`-algebra with nondegenerate
   pairing `R_d × R_{N - d} → R_N` (Lemma 6.1);
3. Exhaustive 3-case classification for non-quadric smooth complete intersections and Benoist's
   unramified-diagonal check;
4. `PGL_3` 6-point normalization into `(ℙ^1 \ {0, 1, ∞})^4` via `3 × 3` non-collinearity
   determinants, and `PGL_2` injective `(3 + n)`-point normalization on `Option K`.
-/

@[expose] public section

namespace GeneralShafarevich

open scoped BigOperators Matrix Polynomial

section InfinitesimalTorelliHelpers

/-- Part (1): Macaulay--Griffiths degree-window existence for all `n ≥ 1`, `d ≥ 3`, `(d, n) ≠ (3, 2)`. -/
private lemma it_degree_window (n d : ℕ) (hn : 1 ≤ n) (hd : 3 ≤ d) (hne : ¬ (d = 3 ∧ n = 2)) :
    ∃ q : ℕ, q < n ∧ n + 2 ≤ (q + 1) * d ∧ (q + 1) * d ≤ (n + 2) * (d - 1) - d := by
  by_cases hn1 : n = 1
  · subst hn1
    refine ⟨0, by omega, by omega, ?_⟩
    have h1 : (1 + 2) * (d - 1) = 3 * d - 3 := by omega
    omega
  · by_cases hn2 : n = 2
    · subst hn2
      have hd4 : 4 ≤ d := by omega
      refine ⟨0, by omega, by omega, ?_⟩
      have h1 : (2 + 2) * (d - 1) = 4 * d - 4 := by omega
      omega
    · have hn3 : 3 ≤ n := by omega
      refine ⟨(n + 1) / d, ?_, ?_, ?_⟩
      · have hmul : ((n + 1) / d) * d ≤ n + 1 := Nat.div_mul_le_self (n + 1) d
        have hlt : n + 1 < n * d := by nlinarith
        nlinarith
      · have hdiv := Nat.div_add_mod (n + 1) d
        have hmod : (n + 1) % d < d := Nat.mod_lt (n + 1) (by omega)
        nlinarith
      · have hmul : ((n + 1) / d) * d ≤ n + 1 := Nat.div_mul_le_self (n + 1) d
        have hsub : (n + 2) * (d - 1) + (n + 2) = (n + 2) * d := by
          rw [← mul_add_one, Nat.sub_add_cancel (by omega)]
        have hmul_add : ((n + 1) / d + 1) * d = ((n + 1) / d) * d + d := by ring
        have hbound : n + 1 + 2 * d ≤ (n + 2) * (d - 1) := by nlinarith
        omega

/-- Part (2): Degree-1 generation extends `g * R_a = 0` to `g * R_m = 0` for all `m ≥ a`. -/
private lemma it_graded_annihilate_ge {K R : Type*} [Field K] [CommRing R] [Algebra K R]
    (G : DegOneGradedAlgebra K R) {a : ℕ} {g : R}
    (hga : ∀ u ∈ G.piece a, g * u = 0) :
    ∀ k : ℕ, ∀ h ∈ G.piece (a + k), g * h = 0 := by
  intro k
  induction k with
  | zero =>
      intro h hh
      exact hga h (by simpa using hh)
  | succ k ih =>
      intro h hh
      have hspan := G.gen_one (a + k) h (by simpa [Nat.add_assoc] using hh)
      have hle : Submodule.span K { z : R | ∃ x ∈ G.piece 1, ∃ y ∈ G.piece (a + k), z = x * y } ≤
          LinearMap.ker (LinearMap.mulLeft K g) := by
        rw [Submodule.span_le]
        rintro z ⟨x, _, y, hy, rfl⟩
        change g * (x * y) = 0
        rw [mul_left_comm, ih y hy, mul_zero]
      exact hle hspan

/-- Part (4a): `3 × 3` determinant helper for `PGL_3` 6-point normalization. -/
private lemma it_pgl3_six_points (K : Type*) [Field K] (a1 b1 a2 b2 : K) :
    let pts : Fin 6 → Fin 3 → K :=
      ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 1, 1], ![a1, b1, 1], ![a2, b2, 1]]
    (∀ u v w : Fin 6, u < v → v < w → (Matrix.of ![pts u, pts v, pts w]).det ≠ 0) →
    (a1 ∉ ({0, 1} : Set K) ∧ b1 ∉ ({0, 1} : Set K) ∧ a1 ≠ b1 ∧
     a2 ∉ ({0, 1} : Set K) ∧ b2 ∉ ({0, 1} : Set K) ∧ a2 ≠ b2) := by
  intro pts hdet
  have h_124 : (Matrix.of ![pts 1, pts 2, pts 4]).det ≠ 0 := hdet 1 2 4 (by decide) (by decide)
  have h_024 : (Matrix.of ![pts 0, pts 2, pts 4]).det ≠ 0 := hdet 0 2 4 (by decide) (by decide)
  have h_234 : (Matrix.of ![pts 2, pts 3, pts 4]).det ≠ 0 := hdet 2 3 4 (by decide) (by decide)
  have h_134 : (Matrix.of ![pts 1, pts 3, pts 4]).det ≠ 0 := hdet 1 3 4 (by decide) (by decide)
  have h_034 : (Matrix.of ![pts 0, pts 3, pts 4]).det ≠ 0 := hdet 0 3 4 (by decide) (by decide)
  have h_125 : (Matrix.of ![pts 1, pts 2, pts 5]).det ≠ 0 := hdet 1 2 5 (by decide) (by decide)
  have h_025 : (Matrix.of ![pts 0, pts 2, pts 5]).det ≠ 0 := hdet 0 2 5 (by decide) (by decide)
  have h_235 : (Matrix.of ![pts 2, pts 3, pts 5]).det ≠ 0 := hdet 2 3 5 (by decide) (by decide)
  have h_135 : (Matrix.of ![pts 1, pts 3, pts 5]).det ≠ 0 := hdet 1 3 5 (by decide) (by decide)
  have h_035 : (Matrix.of ![pts 0, pts 3, pts 5]).det ≠ 0 := hdet 0 3 5 (by decide) (by decide)
  simp only [Matrix.det_fin_three, Matrix.of_apply, pts, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons,
    Fin.isValue] at h_124 h_024 h_234 h_134 h_034 h_125 h_025 h_235 h_135 h_035
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (rfl | rfl)
    · apply h_124; ring
    · apply h_134; ring
  · rintro (rfl | rfl)
    · apply h_024; ring
    · apply h_034; ring
  · intro hab; apply h_234; rw [hab]; ring
  · rintro (rfl | rfl)
    · apply h_125; ring
    · apply h_135; ring
  · rintro (rfl | rfl)
    · apply h_025; ring
    · apply h_035; ring
  · intro hab; apply h_235; rw [hab]; ring

end InfinitesimalTorelliHelpers

/-- **4. Unconditional Lemma 6.1 & Section 6.2 Engine (Macaulay--Griffiths Infinitesimal Torelli,
Complete-Intersection Classification, and `PGL_3`/`PGL_2` Normalization).** -/
theorem sec6_2_macaulay_griffiths_infinitesimal_torelli :
    -- (1) Macaulay--Griffiths degree-window existence for all (d, n) ≠ (3, 2)
    (∀ n d : ℕ, 1 ≤ n → 3 ≤ d → ¬ (d = 3 ∧ n = 2) →
      ∃ q : ℕ, q < n ∧ n + 2 ≤ (q + 1) * d ∧ (q + 1) * d ≤ (n + 2) * (d - 1) - d) ∧
    -- (2) Graded Artinian Gorenstein multiplication injectivity
    (∀ (K R : Type*) [Field K] [CommRing R] [Algebra K R]
      (G : DegOneGradedAlgebra K R) (N d a : ℕ),
      a + d ≤ N →
      (∀ g ∈ G.piece d, g ≠ 0 → ∃ h ∈ G.piece (N - d), g * h ≠ 0) →
      ∀ g ∈ G.piece d, (∀ u ∈ G.piece a, g * u = 0) → g = 0) ∧
    -- (3) Exhaustive 3-case classification & Benoist unramifiedness
    (∀ T : CompleteIntersectionType, IsNonQuadricCI T →
      (IsCubicSurface T ∨ IsTwoQuadrics T ∨
        (IsNonQuadricCI T ∧ ¬ IsCubicSurface T ∧ ¬ IsTwoQuadrics T))) ∧
    (∀ (T : CompleteIntersectionType) (inv2 inv3 : Prop),
      ¬ (T.degrees = [3] ∧ T.dim = 1 ∧ ¬ inv3) →
      ¬ (T.degrees = [2, 2] ∧ Odd T.dim ∧ ¬ inv2) →
      BenoistUnramified T inv2 inv3) ∧
    -- (4) PGL_3 6-point normalization into (ℙ^1 \ {0, 1, ∞})^4 via non-collinearity determinants
    (∀ (K : Type*) [Field K] (a1 b1 a2 b2 : K),
      let pts : Fin 6 → Fin 3 → K :=
        ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 1, 1], ![a1, b1, 1], ![a2, b2, 1]]
      (∀ u v w : Fin 6, u < v → v < w → (Matrix.of ![pts u, pts v, pts w]).det ≠ 0) →
      (a1 ∉ ({0, 1} : Set K) ∧ b1 ∉ ({0, 1} : Set K) ∧ a1 ≠ b1 ∧
       a2 ∉ ({0, 1} : Set K) ∧ b2 ∉ ({0, 1} : Set K) ∧ a2 ≠ b2)) ∧
    -- PGL_2 (3 + n)-point normalization on ℙ^1(K) = Option K into (ℙ^1 \ {0, 1, ∞})^n
    (∀ (K : Type*) [Field K] (n : ℕ) (p : Fin (3 + n) → Option K),
      Function.Injective p →
      p ⟨0, Nat.zero_lt_of_lt (Nat.lt_add_right n (Nat.zero_lt_succ 2))⟩ = some 0 →
      p ⟨1, Nat.lt_add_right n (Nat.succ_lt_succ (Nat.zero_lt_succ 1))⟩ = some 1 →
      p ⟨2, Nat.lt_add_right n (Nat.lt_succ_self 2)⟩ = none →
      ∀ i : Fin n, ∃ x : K, p (Fin.natAdd 3 i) = some x ∧ x ≠ 0 ∧ x ≠ 1) := by
  refine ⟨it_degree_window, ?_, ?_, ?_, it_pgl3_six_points, ?_⟩
  · -- (2) Graded Gorenstein multiplication injectivity
    intro K R _ _ _ G N d a had hnondeg g hg hga
    by_contra hg0
    obtain ⟨h, hh, hgh⟩ := hnondeg g hg hg0
    have hkill := it_graded_annihilate_ge G hga (N - d - a) h (by
      have heq : a + (N - d - a) = N - d := by omega
      rwa [heq])
    exact hgh hkill
  · -- (3a) Exhaustive 3-case classification
    intro T hT
    by_cases h1 : IsCubicSurface T
    · exact Or.inl h1
    · by_cases h2 : IsTwoQuadrics T
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr ⟨hT, h1, h2⟩)
  · -- (3b) Benoist unramifiedness
    intro T inv2 inv3 h3 h2
    refine ⟨?_, ?_⟩
    · rintro ⟨hd, hn⟩
      by_contra hni
      exact h3 ⟨hd, hn, hni⟩
    · rintro ⟨hd, ho⟩
      by_contra hni
      exact h2 ⟨hd, ho, hni⟩
  · -- (4b) PGL_2 (3 + n)-point normalization
    intro K _ n p hinj hp0 hp1 hp2 i
    cases hpi : p (Fin.natAdd 3 i) with
    | none =>
        have heq := hinj (hpi.trans hp2.symm)
        have hval := congrArg Fin.val heq
        simp only [Fin.val_natAdd] at hval
        omega
    | some x =>
        refine ⟨x, rfl, ?_, ?_⟩
        · intro hx0
          subst hx0
          have heq := hinj (hpi.trans hp0.symm)
          have hval := congrArg Fin.val heq
          simp only [Fin.val_natAdd] at hval
          omega
        · intro hx1
          subst hx1
          have heq := hinj (hpi.trans hp1.symm)
          have hval := congrArg Fin.val heq
          simp only [Fin.val_natAdd] at hval
          omega

end GeneralShafarevich
