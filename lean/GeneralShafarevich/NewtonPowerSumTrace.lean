/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib
public import GeneralShafarevich.Core

/-!
# Section 5.1 Engine: Characteristic-Zero Newton Power-Sum Trace & Maximal Root Extraction

Unconditional proof of `sec5_1_newton_power_sum_trace_engine`, supplying the algebraic core
that removes the trivial generic-stabilizer hypothesis in Theorem 5.1.
-/

@[expose] public section

namespace GeneralShafarevich

open scoped BigOperators Polynomial

private lemma power_sum_vanishing_of_charZero
    (K : Type*) [Field K] [CharZero K] (d : ℕ) (u : Fin d → K)
    (hsum : ∀ j : ℕ, 1 ≤ j → j ≤ d → (∑ k : Fin d, (u k) ^ j) = 0) :
    ∀ k : Fin d, u k = 0 := by
  let Q : Polynomial K := ∏ k : Fin d, (1 - Polynomial.C (u k) * Polynomial.X)
  have hQ_deg : Q.natDegree ≤ d := by
    calc
      Q.natDegree ≤ ∑ k : Fin d, (1 - Polynomial.C (u k) * Polynomial.X).natDegree :=
        Polynomial.natDegree_prod_le _ _
      _ ≤ ∑ _k : Fin d, 1 := by
        refine Finset.sum_le_sum fun k _ => ?_
        calc
          (1 - Polynomial.C (u k) * Polynomial.X).natDegree
              ≤ max (1 : Polynomial K).natDegree (Polynomial.C (u k) * Polynomial.X).natDegree :=
            Polynomial.natDegree_sub_le _ _
          _ ≤ 1 := by
            simp only [Polynomial.natDegree_one, max_le_iff, zero_le, true_and]
            calc
              (Polynomial.C (u k) * Polynomial.X).natDegree
                  ≤ (Polynomial.C (u k)).natDegree + Polynomial.X.natDegree :=
                Polynomial.natDegree_mul_le
              _ = 1 := by simp
      _ = d := by simp
  have hQ_eval0 : Q.coeff 0 = 1 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    change Polynomial.evalRingHom 0 Q = 1
    simp [Q, map_prod]
  -- Power series logarithmic derivative identity:
  -- -(Q.derivative : PowerSeries K) = (Q : PowerSeries K) * (∑_m (∑_k u_k^{m+1}) X^m)
  let S : PowerSeries K := PowerSeries.mk fun m => ∑ k : Fin d, (u k) ^ (m + 1)
  have hPS : -((Polynomial.derivative Q : Polynomial K) : PowerSeries K) =
      (Q : PowerSeries K) * S := by
    have hderiv_finset : ∀ s : Finset (Fin d),
        Polynomial.derivative (∏ k ∈ s, (1 - Polynomial.C (u k) * Polynomial.X)) =
          ∑ k ∈ s, -(Polynomial.C (u k)) *
            ∏ l ∈ s.erase k, (1 - Polynomial.C (u l) * Polynomial.X) := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
          rw [Finset.prod_cons, Polynomial.derivative_mul, ih, Finset.sum_cons]
          have hda : Polynomial.derivative (1 - Polynomial.C (u a) * Polynomial.X) =
              -(Polynomial.C (u a)) := by
            simp [Polynomial.derivative_sub, Polynomial.derivative_mul]
          rw [hda, Finset.erase_cons, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun k hk => ?_
          have hka : k ≠ a := fun h => ha (h ▸ hk)
          rw [Finset.erase_cons_of_ne ha hka.symm, Finset.prod_cons]
          ring
    have hderiv : Polynomial.derivative Q =
        ∑ k : Fin d, -(Polynomial.C (u k)) *
          ∏ l ∈ Finset.univ.erase k, (1 - Polynomial.C (u l) * Polynomial.X) :=
      hderiv_finset Finset.univ
    rw [hderiv]
    have hcoe_sum :
        ((∑ k : Fin d, -(Polynomial.C (u k)) *
            ∏ l ∈ Finset.univ.erase k, (1 - Polynomial.C (u l) * Polynomial.X) : Polynomial K) :
            PowerSeries K) =
          ∑ k : Fin d, ((-(Polynomial.C (u k)) *
            ∏ l ∈ Finset.univ.erase k, (1 - Polynomial.C (u l) * Polynomial.X) : Polynomial K) :
            PowerSeries K) := by
      simpa using (map_sum Polynomial.coeToPowerSeries.ringHom
        (fun k : Fin d => -(Polynomial.C (u k)) *
          ∏ l ∈ Finset.univ.erase k, (1 - Polynomial.C (u l) * Polynomial.X)) Finset.univ)
    rw [hcoe_sum, ← Finset.sum_neg_distrib]
    have hS_decomp : S = ∑ k : Fin d, PowerSeries.mk (fun m => (u k) ^ (m + 1)) := by
      ext m
      simp [S, map_sum]
    rw [hS_decomp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hQ_split : (Q : PowerSeries K) =
        ((1 - Polynomial.C (u k) * Polynomial.X : Polynomial K) : PowerSeries K) *
          ((∏ l ∈ Finset.univ.erase k, (1 - Polynomial.C (u l) * Polynomial.X) : Polynomial K) :
            PowerSeries K) := by
      rw [← Polynomial.coe_mul]
      congr 1
      exact (Finset.mul_prod_erase Finset.univ
        (fun l => 1 - Polynomial.C (u l) * Polynomial.X) (Finset.mem_univ k)).symm
    have hgeom :
        ((1 - Polynomial.C (u k) * Polynomial.X : Polynomial K) : PowerSeries K) *
          PowerSeries.mk (fun m => (u k) ^ (m + 1)) =
        PowerSeries.C (u k) := by
      have hlin : ((1 - Polynomial.C (u k) * Polynomial.X : Polynomial K) : PowerSeries K) =
          1 - PowerSeries.C (u k) * PowerSeries.X := by
        simp [Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X]
      rw [hlin, sub_mul, one_mul, mul_assoc]
      ext m
      cases m with
      | zero =>
          simp [PowerSeries.coeff_C]
      | succ m =>
          simp [PowerSeries.coeff_succ_X_mul, pow_succ']
    rw [hQ_split, mul_assoc, mul_comm _ (PowerSeries.mk _), ← mul_assoc, hgeom,
      Polynomial.coe_mul, Polynomial.coe_neg, Polynomial.coe_C, neg_mul, neg_neg]
  -- Extract coefficient n - 1 for every 1 ≤ n ≤ d
  have hQ_coeff_zero : ∀ n : ℕ, 1 ≤ n → n ≤ d → Q.coeff n = 0 := by
    intro n hn1 hnd
    have hcoeff := congrArg (PowerSeries.coeff (n - 1)) hPS
    have hLHS : (PowerSeries.coeff (n - 1)) (-((Polynomial.derivative Q : Polynomial K) : PowerSeries K)) =
        -((n : K) * Q.coeff n) := by
      rw [map_neg, Polynomial.coeff_coe, Polynomial.coeff_derivative]
      have hsucc : n - 1 + 1 = n := Nat.sub_add_cancel hn1
      have hcast : ((n - 1 : ℕ) : K) + 1 = (n : K) := by exact_mod_cast hsucc
      rw [hsucc, mul_comm, hcast]
    have hRHS : (PowerSeries.coeff (n - 1)) ((Q : PowerSeries K) * S) = 0 := by
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b => (PowerSeries.coeff a) (Q : PowerSeries K) * (PowerSeries.coeff b) S) (n - 1)]
      refine Finset.sum_eq_zero fun r hr => ?_
      rw [Finset.mem_range] at hr
      have hS_zero : (PowerSeries.coeff (n - 1 - r)) S = 0 := by
        simp only [S, PowerSeries.coeff_mk]
        exact hsum (n - 1 - r + 1) (by omega) (by omega)
      rw [hS_zero, mul_zero]
    rw [hLHS, hRHS, neg_eq_zero] at hcoeff
    have hn_ne : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact (mul_eq_zero.mp hcoeff).resolve_left hn_ne
  have hQ_eq_one : Q = 1 := by
    ext n
    rcases n with _ | n
    · simp [hQ_eval0]
    · simp only [Polynomial.coeff_one, Nat.succ_ne_zero, ↓reduceIte]
      by_cases hle : n + 1 ≤ d
      · exact hQ_coeff_zero (n + 1) (by omega) hle
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  intro k
  by_contra huk
  have hev := congrArg (Polynomial.eval (u k)⁻¹) hQ_eq_one
  have hzero : Q.eval (u k)⁻¹ = 0 := by
    simp only [Q, Polynomial.eval_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
    simp [mul_inv_cancel₀ huk]
  rw [hzero, Polynomial.eval_one] at hev
  exact zero_ne_one hev

private lemma integral_closure_root_descent
    (R : Type*) [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    (a : ℕ) (r : R) (q : FractionRing R)
    (ha : 1 ≤ a) (hq : q ^ a = algebraMap R (FractionRing R) r) :
    ∃ s : R, algebraMap R (FractionRing R) s = q ∧ s ^ a = r := by
  have hint : IsIntegral R q := by
    refine ⟨Polynomial.X ^ a - Polynomial.C r, ?_, ?_⟩
    · exact Polynomial.monic_X_pow_sub_C r (by omega)
    · simp [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C, hq]
  rcases (IsIntegrallyClosed.isIntegral_iff.mp hint) with ⟨s, hs⟩
  refine ⟨s, hs, ?_⟩
  apply IsFractionRing.injective R (FractionRing R)
  rw [map_pow, hs, hq]

private lemma maximal_root_extraction
    (R : Type*) [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    (M : ℕ) (r : R) (hM : 1 ≤ M) :
    ∃ (a : ℕ) (s : R),
      1 ≤ a ∧ a ∣ M ∧ s ^ a = r ∧
      ∀ (b : ℕ) (q : FractionRing R),
        2 ≤ b → (a * b) ∣ M → q ^ b = algebraMap R (FractionRing R) s → False := by
  classical
  let S : Finset ℕ := (Nat.divisors M).filter (fun a => ∃ s : R, s ^ a = r)
  have h1S : 1 ∈ S := by
    simp only [S, Finset.mem_filter, Nat.mem_divisors]
    exact ⟨⟨one_dvd M, by omega⟩, ⟨r, pow_one r⟩⟩
  have hSne : S.Nonempty := ⟨1, h1S⟩
  let a : ℕ := S.max' hSne
  have haS : a ∈ S := Finset.max'_mem S hSne
  simp only [S, Finset.mem_filter, Nat.mem_divisors] at haS
  rcases haS with ⟨⟨haM, _⟩, ⟨s, hs⟩⟩
  have ha1 : 1 ≤ a := Nat.pos_of_dvd_of_pos haM (by omega)
  refine ⟨a, s, ha1, haM, hs, ?_⟩
  intro b q hb habM hq
  rcases integral_closure_root_descent R b s q (by omega) hq with ⟨t, _, ht⟩
  have habS : a * b ∈ S := by
    simp only [S, Finset.mem_filter, Nat.mem_divisors]
    refine ⟨⟨habM, by omega⟩, ⟨t, ?_⟩⟩
    rw [pow_mul', ht, hs]
  have hle : a * b ≤ a := Finset.le_max' S (a * b) habS
  nlinarith

/-- **2. Unconditional Section 5.1 Engine (Newton Power-Sum Trace & Maximal Root Extraction).** -/
theorem sec5_1_newton_power_sum_trace_engine :
    -- (1) Newton power-sum vanishing in characteristic zero
    (∀ (K : Type*) [Field K] [CharZero K] (d : ℕ) (u : Fin d → K),
      (∀ j : ℕ, 1 ≤ j → j ≤ d → (∑ k : Fin d, (u k) ^ j) = 0) →
      ∀ k : Fin d, u k = 0) ∧
    (∀ (K : Type*) [Field K] [CharZero K] (d : ℕ) (u : Fin d → K),
      (∃ k : Fin d, u k ≠ 0) →
      ∃ j : ℕ, 1 ≤ j ∧ j ≤ d ∧ (∑ k : Fin d, (u k) ^ j) ≠ 0) ∧
    -- (2) Integral-closure root descent and maximal-root extraction
    (∀ (R : Type*) [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
      (a : ℕ) (r : R) (q : FractionRing R),
      1 ≤ a → q ^ a = algebraMap R (FractionRing R) r →
      ∃ s : R, algebraMap R (FractionRing R) s = q ∧ s ^ a = r) ∧
    (∀ (R : Type*) [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
      (M : ℕ) (r : R), 1 ≤ M →
      ∃ (a : ℕ) (s : R),
        1 ≤ a ∧ a ∣ M ∧ s ^ a = r ∧
        ∀ (b : ℕ) (q : FractionRing R),
          2 ≤ b → (a * b) ∣ M → q ^ b = algebraMap R (FractionRing R) s → False) := by
  refine ⟨power_sum_vanishing_of_charZero, ?_, integral_closure_root_descent, maximal_root_extraction⟩
  intro K _ _ d u ⟨k, hk⟩
  by_contra hall
  push Not at hall
  exact hk (power_sum_vanishing_of_charZero K d u hall k)

end GeneralShafarevich
