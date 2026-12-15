/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib
public import GeneralShafarevich.Core

/-!
# Theorem 1.5: Unconditional Non-Normal Plane-Cubic Algebraic & Dual-Number Obstruction

Concrete algebraic proof of `thm5_nonnormal_plane_cubic_counterexample` over
`A = ℤ[1/2, s, 3t, t^2, t^3]` inside its normalization `B = ℤ[1/2, s, t]`.
-/

@[expose] public section

namespace GeneralShafarevich

open scoped BigOperators Matrix Polynomial

private lemma sVar_mem_counterexSubring : sVar ∈ counterexSubring :=
  Algebra.subset_adjoin (by simp)

private lemma three_mul_tVar_mem_counterexSubring :
    (3 : CounterexNormRing) * tVar ∈ counterexSubring :=
  Algebra.subset_adjoin (by simp)

private lemma tVar_sq_mem_counterexSubring : tVar ^ 2 ∈ counterexSubring :=
  Algebra.subset_adjoin (by simp)

private lemma tVar_cube_mem_counterexSubring : tVar ^ 3 ∈ counterexSubring :=
  Algebra.subset_adjoin (by simp)

private lemma tVar_pow_mem_of_two_le : ∀ k : ℕ, 2 ≤ k → tVar ^ k ∈ counterexSubring
  | 0, h => absurd h (by omega)
  | 1, h => absurd h (by omega)
  | 2, _ => tVar_sq_mem_counterexSubring
  | 3, _ => tVar_cube_mem_counterexSubring
  | k + 4, _ => by
      have hk : tVar ^ (k + 2) ∈ counterexSubring := tVar_pow_mem_of_two_le (k + 2) (by omega)
      have h2 : tVar ^ 2 ∈ counterexSubring := tVar_sq_mem_counterexSubring
      rw [show k + 4 = (k + 2) + 2 from rfl, pow_add]
      exact counterexSubring.mul_mem hk h2

private lemma piR_sVar :
    piR sVar = TrivSqZeroExt.inlHom (Polynomial (ZMod 3)) (Polynomial (ZMod 3)) Polynomial.X := by
  simp [piR, sVar]

private lemma piR_tVar : piR tVar = DualNumber.eps := by
  simp [piR, tVar]

private lemma piR_snd_eq_zero_of_mem (a : CounterexNormRing) (ha : a ∈ counterexSubring) :
    (piR a).snd = 0 := by
  refine Algebra.adjoin_induction
    (p := fun x _ => (piR x).snd = 0) ?_ ?_ ?_ ?_ ha
  · intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · simp [piR_sVar]
    · rw [map_mul, map_ofNat, piR_tVar]
      have h30 : (3 : ReductionRing) = 0 := by
        change ((3 : ℕ) : DualNumber (Polynomial (ZMod 3))) = 0
        rw [← map_natCast (TrivSqZeroExt.inlHom (Polynomial (ZMod 3)) (Polynomial (ZMod 3))),
          ← map_natCast Polynomial.C]
        have hz : ((3 : ℕ) : ZMod 3) = 0 := rfl
        rw [hz, map_zero, map_zero]
      rw [h30, zero_mul]
      rfl
    · rw [map_pow, piR_tVar, sq, DualNumber.eps_mul_eps]
      rfl
    · rw [map_pow, piR_tVar]
      have h3 : (DualNumber.eps : ReductionRing) ^ 3 = 0 := by
        rw [pow_succ, sq, DualNumber.eps_mul_eps, zero_mul]
      rw [h3]
      rfl
  · intro r
    change (piR (MvPolynomial.C r)).snd = 0
    simp [piR]
  · intro x y _ _ hx hy
    rw [map_add, TrivSqZeroExt.snd_add, hx, hy, add_zero]
  · intro x y _ _ hx hy
    rw [map_mul, TrivSqZeroExt.snd_mul, hx, hy]
    simp

private lemma piR_tVar_snd : (piR tVar).snd = 1 := by
  rw [piR_tVar]
  rfl

private lemma tVar_not_mem_counterexSubring : tVar ∉ counterexSubring := by
  intro ht
  have h0 : (piR tVar).snd = 0 := piR_snd_eq_zero_of_mem tVar ht
  have h1 : (piR tVar).snd = 1 := piR_tVar_snd
  have h01 : (1 : Polynomial (ZMod 3)) = 0 := h1.symm.trans h0
  exact one_ne_zero h01

private lemma counterexNormRing_decomp (x : CounterexNormRing) :
    ∃ a b : counterexSubring, x = (a : CounterexNormRing) + (b : CounterexNormRing) * tVar := by
  induction x using MvPolynomial.induction_on' with
  | monomial m c =>
    have hmon : MvPolynomial.monomial m c =
        MvPolynomial.C c * sVar ^ (m 0) * tVar ^ (m 1) := by
      have hm : m = Finsupp.single (0 : Fin 2) (m 0) + Finsupp.single (1 : Fin 2) (m 1) := by
        ext k
        fin_cases k <;> simp
      conv_lhs => rw [hm]
      simp only [sVar, tVar, MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial,
        MvPolynomial.monomial_mul_monomial, mul_one]
    have hcs : MvPolynomial.C c * sVar ^ (m 0) ∈ counterexSubring := by
      refine counterexSubring.mul_mem (counterexSubring.algebraMap_mem c) ?_
      exact counterexSubring.pow_mem sVar_mem_counterexSubring (m 0)
    match hk : m 1 with
    | 0 =>
        refine ⟨⟨MvPolynomial.C c * sVar ^ (m 0), hcs⟩, 0, ?_⟩
        simp [hmon, hk]
    | 1 =>
        refine ⟨0, ⟨MvPolynomial.C c * sVar ^ (m 0), hcs⟩, ?_⟩
        simp [hmon, hk]
    | k + 2 =>
        have htk : tVar ^ (k + 2) ∈ counterexSubring := tVar_pow_mem_of_two_le (k + 2) (by omega)
        refine ⟨⟨MvPolynomial.C c * sVar ^ (m 0) * tVar ^ (k + 2),
          counterexSubring.mul_mem hcs htk⟩, 0, ?_⟩
        simp [hmon, hk]
  | add p q hp hq =>
    rcases hp with ⟨a1, b1, rfl⟩
    rcases hq with ⟨a2, b2, rfl⟩
    refine ⟨a1 + a2, b1 + b2, ?_⟩
    push_cast
    ring

private lemma isIntegral_tVar_counterexSubring : IsIntegral counterexSubring tVar := by
  refine ⟨Polynomial.X ^ 2 - Polynomial.C ⟨tVar ^ 2, tVar_sq_mem_counterexSubring⟩, ?_, ?_⟩
  · exact Polynomial.monic_X_pow_sub_C _ (by decide)
  · simp [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]

private lemma isIntegral_counterexNormRing (x : CounterexNormRing) :
    IsIntegral counterexSubring x := by
  rcases counterexNormRing_decomp x with ⟨a, b, rfl⟩
  have ha : IsIntegral counterexSubring (a : CounterexNormRing) := isIntegral_algebraMap
  have hb : IsIntegral counterexSubring (b : CounterexNormRing) := isIntegral_algebraMap
  exact ha.add (hb.mul isIntegral_tVar_counterexSubring)

private lemma coeff_mem_of_C_mem {c : CounterexNormRing} (hc : c ∈ counterexSubring)
    (m : Fin 3 →₀ ℕ) : (MvPolynomial.C c : MvPolynomial (Fin 3) CounterexNormRing).coeff m ∈
      counterexSubring := by
  rw [MvPolynomial.coeff_C]
  split_ifs
  · exact hc
  · exact counterexSubring.zero_mem

private lemma coeff_mem_of_X (k : Fin 3) (m : Fin 3 →₀ ℕ) :
    (MvPolynomial.X k : MvPolynomial (Fin 3) CounterexNormRing).coeff m ∈ counterexSubring := by
  rw [MvPolynomial.coeff_X]
  split_ifs
  · exact counterexSubring.one_mem
  · exact counterexSubring.zero_mem

private lemma coeff_mem_add {p q : MvPolynomial (Fin 3) CounterexNormRing}
    (hp : ∀ m, p.coeff m ∈ counterexSubring) (hq : ∀ m, q.coeff m ∈ counterexSubring)
    (m : Fin 3 →₀ ℕ) : (p + q).coeff m ∈ counterexSubring := by
  change (p.coeff + q.coeff) m ∈ counterexSubring
  rw [Finsupp.add_apply]
  exact counterexSubring.add_mem (hp m) (hq m)

private lemma coeff_mem_sub {p q : MvPolynomial (Fin 3) CounterexNormRing}
    (hp : ∀ m, p.coeff m ∈ counterexSubring) (hq : ∀ m, q.coeff m ∈ counterexSubring)
    (m : Fin 3 →₀ ℕ) : (p - q).coeff m ∈ counterexSubring := by
  rw [MvPolynomial.coeff_sub]
  exact counterexSubring.sub_mem (hp m) (hq m)

private lemma coeff_mem_mul {p q : MvPolynomial (Fin 3) CounterexNormRing}
    (hp : ∀ m, p.coeff m ∈ counterexSubring) (hq : ∀ m, q.coeff m ∈ counterexSubring)
    (m : Fin 3 →₀ ℕ) : (p * q).coeff m ∈ counterexSubring := by
  rw [MvPolynomial.coeff_mul]
  exact counterexSubring.sum_mem fun x _ => counterexSubring.mul_mem (hp x.1) (hq x.2)

private lemma coeff_mem_pow {p : MvPolynomial (Fin 3) CounterexNormRing}
    (hp : ∀ m, p.coeff m ∈ counterexSubring) :
    ∀ n m, (p ^ n).coeff m ∈ counterexSubring
  | 0, m => by
      simpa using coeff_mem_of_C_mem counterexSubring.one_mem m
  | n + 1, m => by
      rw [pow_succ]
      exact coeff_mem_mul (coeff_mem_pow hp n) hp m

private lemma cubicFi_expansion (i : ℕ) :
    let x : MvPolynomial (Fin 3) CounterexNormRing := MvPolynomial.X 0
    let y : MvPolynomial (Fin 3) CounterexNormRing := MvPolynomial.X 1
    let z : MvPolynomial (Fin 3) CounterexNormRing := MvPolynomial.X 2
    cubicFi i =
      (y ^ 2 * z - x ^ 3 + x * z ^ 2) +
      MvPolynomial.C ((3 : CounterexNormRing) * tVar * sVar ^ i) *
        (y * z ^ 2 - x ^ 2 * y) +
      MvPolynomial.C (tVar ^ 2 * sVar ^ (2 * i)) *
        (z ^ 3 - (3 : MvPolynomial (Fin 3) CounterexNormRing) * x * y ^ 2) -
      MvPolynomial.C (tVar ^ 3 * sVar ^ (3 * i)) * y ^ 3 := by
  dsimp only
  unfold cubicFi cubicF
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, MvPolynomial.aeval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [show (2 * i) = i * 2 from mul_comm 2 i, show (3 * i) = i * 3 from mul_comm 3 i,
    pow_mul, pow_mul]
  ring

private lemma cubicFi_coeff_mem (i : ℕ) (m : Fin 3 →₀ ℕ) :
    (cubicFi i).coeff m ∈ counterexSubring := by
  rw [cubicFi_expansion i]
  have hx : ∀ k, (MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) CounterexNormRing).coeff k ∈
      counterexSubring := coeff_mem_of_X 0
  have hy : ∀ k, (MvPolynomial.X (1 : Fin 3) : MvPolynomial (Fin 3) CounterexNormRing).coeff k ∈
      counterexSubring := coeff_mem_of_X 1
  have hz : ∀ k, (MvPolynomial.X (2 : Fin 3) : MvPolynomial (Fin 3) CounterexNormRing).coeff k ∈
      counterexSubring := coeff_mem_of_X 2
  have hc3 : (3 : CounterexNormRing) * tVar * sVar ^ i ∈ counterexSubring :=
    counterexSubring.mul_mem three_mul_tVar_mem_counterexSubring
      (counterexSubring.pow_mem sVar_mem_counterexSubring i)
  have hc2 : tVar ^ 2 * sVar ^ (2 * i) ∈ counterexSubring :=
    counterexSubring.mul_mem tVar_sq_mem_counterexSubring
      (counterexSubring.pow_mem sVar_mem_counterexSubring (2 * i))
  have hc3' : tVar ^ 3 * sVar ^ (3 * i) ∈ counterexSubring :=
    counterexSubring.mul_mem tVar_cube_mem_counterexSubring
      (counterexSubring.pow_mem sVar_mem_counterexSubring (3 * i))
  have h3const : ∀ k, (3 : MvPolynomial (Fin 3) CounterexNormRing).coeff k ∈ counterexSubring := by
    intro k
    have h3eq : (3 : MvPolynomial (Fin 3) CounterexNormRing) =
        MvPolynomial.C (3 : CounterexNormRing) := (map_ofNat MvPolynomial.C 3).symm
    rw [h3eq]
    exact coeff_mem_of_C_mem (counterexSubring.natCast_mem 3) k
  refine coeff_mem_sub (coeff_mem_add (coeff_mem_add ?_ ?_) ?_) ?_ m
  · exact coeff_mem_add
      (coeff_mem_sub (coeff_mem_mul (coeff_mem_pow hy 2) hz) (coeff_mem_pow hx 3))
      (coeff_mem_mul hx (coeff_mem_pow hz 2))
  · exact coeff_mem_mul (coeff_mem_of_C_mem hc3)
      (coeff_mem_sub (coeff_mem_mul hy (coeff_mem_pow hz 2))
        (coeff_mem_mul (coeff_mem_pow hx 2) hy))
  · exact coeff_mem_mul (coeff_mem_of_C_mem hc2)
      (coeff_mem_sub (coeff_mem_pow hz 3)
        (coeff_mem_mul (coeff_mem_mul h3const hx) (coeff_mem_pow hy 2)))
  · exact coeff_mem_mul (coeff_mem_of_C_mem hc3') (coeff_mem_pow hy 3)

private lemma projectiveCubicSmooth_of_two_ne_zero (k : Type*) [Field k] (h2 : (2 : k) ≠ 0) :
    ProjectiveCubicSmooth k := by
  intro x y z hF hFx hFy hFz
  by_cases hz : z = 0
  · subst hz
    have hy2 : y ^ 2 = 0 := by simpa using hFz
    have hy : y = 0 := sq_eq_zero_iff.mp hy2
    subst hy
    have hx3 : x ^ 3 = 0 := by
      have : -x ^ 3 = 0 := by simpa using hF
      exact neg_eq_zero.mp this
    have hx : x = 0 := eq_zero_of_pow_eq_zero hx3
    exact ⟨hx, rfl, rfl⟩
  · have hy : y = 0 := by
      have h2z : (2 : k) * z ≠ 0 := mul_ne_zero h2 hz
      have : ((2 : k) * z) * y = 0 := by linear_combination hFy
      exact (mul_eq_zero.mp this).resolve_left h2z
    subst hy
    have hx : x = 0 := by
      have h2z : (2 : k) * z ≠ 0 := mul_ne_zero h2 hz
      have : ((2 : k) * z) * x = 0 := by linear_combination hFz
      exact (mul_eq_zero.mp this).resolve_left h2z
    subst hx
    have hz2 : z ^ 2 = 0 := by simpa using hFx
    exact absurd (sq_eq_zero_iff.mp hz2) hz

private lemma ellDerivation_affineCubicF3 : ellDerivation affineCubicF3 = 0 := by
  unfold ellDerivation affineCubicF3
  dsimp only
  rw [show (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) (ZMod 3)) ^ 2 =
      MvPolynomial.X 1 * MvPolynomial.X 1 from sq _,
    show (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) (ZMod 3)) ^ 3 =
      MvPolynomial.X 0 * MvPolynomial.X 0 * MvPolynomial.X 0 from by ring]
  simp only [map_add, map_sub, Derivation.leibniz, smul_eq_mul, MvPolynomial.pderiv_X,
    Pi.single_apply, Fin.reduceEq, ↓reduceIte, mul_zero, sub_zero, add_zero, zero_sub, mul_one]
  have h3 : (3 : MvPolynomial (Fin 2) (ZMod 3)) = 0 := by
    have hz : (3 : ZMod 3) = 0 := rfl
    have := congrArg (MvPolynomial.C (σ := Fin 2)) hz
    simpa only [map_ofNat, map_zero] using this
  linear_combination
    (MvPolynomial.X (1 : Fin 2) - MvPolynomial.X 0 * MvPolynomial.X 0 * MvPolynomial.X 1) * h3

private lemma degree_comparison_tensor
    (V : Type*) [AddCommGroup V] [Module (ZMod 3) V] (i j : ℕ) (v w : V)
    (hv : v ≠ 0) (_hw : w ≠ 0)
    (heq : TensorProduct.tmul (ZMod 3) (Polynomial.X ^ i : Polynomial (ZMod 3)) v =
      TensorProduct.tmul (ZMod 3) (Polynomial.X ^ j : Polynomial (ZMod 3)) w) :
    i = j := by
  let coeffI : Polynomial (ZMod 3) →ₗ[ZMod 3] ZMod 3 := Polynomial.lcoeff (ZMod 3) i
  let bilin : Polynomial (ZMod 3) →ₗ[ZMod 3] V →ₗ[ZMod 3] V :=
    LinearMap.mk₂ (ZMod 3) (fun p x => (coeffI p) • x)
      (fun p1 p2 x => by rw [map_add, add_smul])
      (fun r p x => by rw [map_smul, smul_eq_mul, mul_smul])
      (fun p x1 x2 => by rw [smul_add])
      (fun r p x => by rw [smul_comm])
  have h := congrArg (TensorProduct.lift bilin) heq
  simp only [TensorProduct.lift.tmul, bilin, LinearMap.mk₂_apply, coeffI,
    Polynomial.lcoeff_apply, Polynomial.coeff_X_pow, ↓reduceIte, one_smul] at h
  by_contra hij
  simp only [hij, ↓reduceIte, zero_smul] at h
  exact hv h

private lemma unipotent_inv_mul_gen {R : Type*} [CommRing R] (u : R) :
    !![(1 : R), -u, u ^ 2; 0, 1, -u; 0, 0, 1] * !![(1 : R), u, 0; 0, 1, u; 0, 0, 1] = 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;> (simp [Matrix.mul_apply, Fin.sum_univ_three]; try ring)

private lemma unipotent_mul_inv_gen {R : Type*} [CommRing R] (u : R) :
    !![(1 : R), u, 0; 0, 1, u; 0, 0, 1] * !![(1 : R), -u, u ^ 2; 0, 1, -u; 0, 0, 1] = 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;> (simp [Matrix.mul_apply, Fin.sum_univ_three]; try ring)

/-- **1. Unconditional Theorem 1.5 Algebraic & Dual-Number Obstruction (Section 6.4).** -/
theorem thm5_nonnormal_plane_cubic_counterexample :
    -- (1) Non-normality & finite integrality of B = ℤ[1/2, s, t] over A = ℤ[1/2, s, 3t, t^2, t^3]
    (tVar ∉ counterexSubring ∧
      (3 : CounterexNormRing) * tVar ∈ counterexSubring ∧
      tVar ^ 2 ∈ counterexSubring ∧
      tVar ^ 3 ∈ counterexSubring ∧
      (∀ x : CounterexNormRing, ∃ a b : counterexSubring, x = (a : CounterexNormRing) + (b : CounterexNormRing) * tVar) ∧
      (∀ x : CounterexNormRing, IsIntegral counterexSubring x)) ∧
    -- (2) Exact cubic expansion & A-coefficient membership for every i : ℕ
    (∀ i : ℕ,
      let x : MvPolynomial (Fin 3) CounterexNormRing := MvPolynomial.X 0
      let y : MvPolynomial (Fin 3) CounterexNormRing := MvPolynomial.X 1
      let z : MvPolynomial (Fin 3) CounterexNormRing := MvPolynomial.X 2
      cubicFi i =
        (y ^ 2 * z - x ^ 3 + x * z ^ 2) +
        MvPolynomial.C ((3 : CounterexNormRing) * tVar * sVar ^ i) *
          (y * z ^ 2 - x ^ 2 * y) +
        MvPolynomial.C (tVar ^ 2 * sVar ^ (2 * i)) *
          (z ^ 3 - (3 : MvPolynomial (Fin 3) CounterexNormRing) * x * y ^ 2) -
        MvPolynomial.C (tVar ^ 3 * sVar ^ (3 * i)) * y ^ 3 ∧
      ∀ m : Fin 3 →₀ ℕ, (cubicFi i).coeff m ∈ counterexSubring) ∧
    -- (3) Unipotent GL_3(B) equivalence and smoothness over every field of characteristic ≠ 2
    ((∀ i : ℕ,
        (unipotentMatrix i).det = 1 ∧
        unipotentMatrixInv i * unipotentMatrix i = 1 ∧
        unipotentMatrix i * unipotentMatrixInv i = 1) ∧
      (∀ (k : Type*) [Field k], (2 : k) ≠ 0 → ProjectiveCubicSmooth k)) ∧
    -- (4) Reduction π_R : B →+* 𝔽_3[s][ε]/(ε^2) kills ε-part on A while π_R(t) = ε ≠ 0
    ((∀ a : CounterexNormRing, a ∈ counterexSubring → (piR a).snd = 0) ∧
      piR tVar = DualNumber.eps ∧
      (piR tVar).snd = 1) ∧
    -- (5) Characteristic-3 derivation D(x)=y, D(y)=1 is a nonzero derivation annihilating f
    (ellDerivation affineCubicF3 = 0 ∧
      ellDerivation (MvPolynomial.X 0) = MvPolynomial.X 1 ∧
      ellDerivation (MvPolynomial.X 1) = 1 ∧
      (∀ P Q : MvPolynomial (Fin 2) (ZMod 3),
        ellDerivation (P + Q) = ellDerivation P + ellDerivation Q ∧
        ellDerivation (P * Q) = P * ellDerivation Q + Q * ellDerivation P)) ∧
    -- (6) Infinitesimal degree comparison forcing i = j (both scalar and Der ⊗ 𝔽_3[s] forms)
    ((∀ (i j : ℕ) (c : ZMod 3), c ≠ 0 →
        (Polynomial.X ^ i * Polynomial.C c : Polynomial (ZMod 3)) = Polynomial.X ^ j → i = j) ∧
      (∀ (V : Type*) [AddCommGroup V] [Module (ZMod 3) V] (i j : ℕ) (v w : V),
        v ≠ 0 → w ≠ 0 →
        TensorProduct.tmul (ZMod 3) (Polynomial.X ^ i : Polynomial (ZMod 3)) v =
          TensorProduct.tmul (ZMod 3) (Polynomial.X ^ j : Polynomial (ZMod 3)) w →
        i = j)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨tVar_not_mem_counterexSubring, three_mul_tVar_mem_counterexSubring,
      tVar_sq_mem_counterexSubring, tVar_cube_mem_counterexSubring,
      counterexNormRing_decomp, isIntegral_counterexNormRing⟩
  · intro i
    exact ⟨cubicFi_expansion i, cubicFi_coeff_mem i⟩
  · refine ⟨fun i => ⟨?_, ?_, ?_⟩, projectiveCubicSmooth_of_two_ne_zero⟩
    · simp [unipotentMatrix, Matrix.det_fin_three]
    · exact unipotent_inv_mul_gen (tVar * sVar ^ i)
    · exact unipotent_mul_inv_gen (tVar * sVar ^ i)
  · exact ⟨piR_snd_eq_zero_of_mem, piR_tVar, piR_tVar_snd⟩
  · refine ⟨ellDerivation_affineCubicF3, ?_, ?_, ?_⟩
    · unfold ellDerivation
      simp [MvPolynomial.pderiv_X]
    · unfold ellDerivation
      simp [MvPolynomial.pderiv_X]
    · intro P Q
      constructor
      · unfold ellDerivation
        simp only [map_add]
        ring
      · unfold ellDerivation
        simp only [Derivation.leibniz, smul_eq_mul]
        ring
  · refine ⟨?_, degree_comparison_tensor⟩
    intro i j c hc heq
    have h := congrArg (fun p : Polynomial (ZMod 3) => p.coeff i) heq
    simp only [Polynomial.coeff_mul_C, Polynomial.coeff_X_pow, ↓reduceIte, one_mul] at h
    by_contra hij
    simp only [hij, ↓reduceIte] at h
    exact hc h

end GeneralShafarevich
