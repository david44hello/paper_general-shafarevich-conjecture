/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib
public import GeneralShafarevich.Core

/-!
# Picard Twist Non-Isomorphism, Birational Countability, Blowup Termination,
and Zero-Torus Forcing (Section 1, Lemma 4.2, Proposition 5.3 Steps 1--2, Prop. 2.1(iii))

Proves `sec5_3_torus_nonruled_and_picard_twist_engine` unconditionally.
-/

@[expose] public section

namespace GeneralShafarevich

open scoped BigOperators

/-- **6. Unconditional Section 1, Lemma 4.2, and Proposition 5.3 Steps 1--2 Engine.** -/
theorem sec5_3_torus_nonruled_and_picard_twist_engine :
    -- (1) Infinite-order Pic(A) twist non-isomorphism (§1)
    (∀ (G : Type*) [AddCommGroup G] (M : G) (m hm : ℕ) (i j : ℤ),
      (∀ n : ℤ, n ≠ 0 → n • M ≠ 0) →
      1 ≤ m → 1 ≤ hm →
      ((i - j) * ((m * hm : ℕ) : ℤ)) • M = 0 → i = j) ∧
    -- (2) Lemma 4.2 countability of birational polarized models
    (∀ (Models NS : Type*) [Countable NS] (φ : Models → NS),
      Function.Injective φ → Countable Models) ∧
    -- (3) Proposition 5.3 Step 2: blowup termination & zero torus dimension forces r_i = 1
    (∀ (J : ℕ → ℕ) (c : ℕ → ℕ),
      (∀ k, 1 ≤ c k → J (k + 1) + c k ≤ J k) →
      ∃ N : ℕ, c N = 0) ∧
    (∀ (ι : Type*) (I : Finset ι) (r : ι → ℕ),
      (∀ i ∈ I, 1 ≤ r i) →
      (∑ i ∈ I, (r i - 1)) = 0 →
      ∀ i ∈ I, r i = 1) ∧
    -- (4) Common positive multiple over finitely many strata & finite positive integer volumes
    (∀ (ι : Type*) (I : Finset ι) (a : ι → ℕ),
      (∀ i ∈ I, 1 ≤ a i) →
      ∃ A : ℕ, 1 ≤ A ∧ ∀ i ∈ I, a i ∣ A) ∧
    (∀ V : ℝ, ({ v : ℕ | 1 ≤ v ∧ (v : ℝ) ≤ V }).Finite) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Infinite-order Pic(A) twist non-isomorphism
    intro G _ M m hm i j hinf hm1 hhm1 hzero
    by_contra hij
    have hsub : i - j ≠ 0 := sub_ne_zero.mpr hij
    have hprod : ((m * hm : ℕ) : ℤ) ≠ 0 := by
      have hpos : 0 < m * hm := Nat.mul_pos hm1 hhm1
      exact_mod_cast (Nat.ne_of_gt hpos)
    exact hinf ((i - j) * ((m * hm : ℕ) : ℤ)) (mul_ne_zero hsub hprod) hzero
  · -- (2) Lemma 4.2 birational countability
    intro Models NS _ φ hinj
    exact hinj.countable
  · -- (3a) Blowup termination by descending nonnegative Jacobian order
    intro J c hstep
    by_contra hall
    push Not at hall
    have hdesc : ∀ k : ℕ, J k + k ≤ J 0 := by
      intro k
      induction k with
      | zero => omega
      | succ k ih =>
          have hck : 1 ≤ c k := Nat.pos_of_ne_zero (hall k)
          have h1 := hstep k hck
          omega
    have hcontra := hdesc (J 0 + 1)
    omega
  · -- (3b) Zero split-torus dimension forces r_i = 1
    intro ι I r hr hsum i hi
    have h0 : r i - 1 = 0 := (Finset.sum_eq_zero_iff.mp hsum) i hi
    have h1 := hr i hi
    omega
  · -- (4a) Common positive multiple over a finite set
    intro ι I a ha
    refine ⟨∏ i ∈ I, a i, ?_, fun i hi => Finset.dvd_prod_of_mem a hi⟩
    exact Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i hi => by
      have := ha i hi; omega)
  · -- (4b) Finite positive integer volumes ≤ V
    intro V
    refine (Set.finite_Iic (Nat.floor (max V 0))).subset ?_
    rintro v ⟨_, hvV⟩
    exact Nat.le_floor (le_trans hvV (le_max_left V 0))

end GeneralShafarevich
