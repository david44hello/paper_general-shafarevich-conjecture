/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib
public import GeneralShafarevich.Core

/-!
# Section 5.2 Engine: Polynomial `2d + 1` Cross-Product Interpolation, Persistence Induction, and Descent

Unconditional proof of `sec5_2_cross_product_interpolation_and_descent`.
-/

@[expose] public section

namespace GeneralShafarevich

open scoped BigOperators Polynomial

private lemma eqRec_of_heq {α : Type*} {P : α → Type*} {a b : α} (h : a = b)
    {x : P a} {y : P b} (he : HEq x y) : (h ▸ x) = y := by
  cases h
  exact eq_of_heq he

/-- **3. Unconditional Section 5.2 Engine (Polynomial `2d + 1` Cross-Product Interpolation,
Persistence Induction, and Non-Normal Unramified Descent).** -/
theorem sec5_2_cross_product_interpolation_and_descent :
    -- (1) Projective 2d + 1 cross-product interpolation
    (∀ (K : Type*) [Field K] (N d : ℕ) (f g : Fin (N + 1) → Polynomial K)
      (pts : Fin (2 * d + 1) → K),
      Function.Injective pts →
      (∀ i, (f i).natDegree ≤ d) →
      (∀ j, (g j).natDegree ≤ d) →
      (∀ i j m, (f i).eval (pts m) * (g j).eval (pts m) =
        (f j).eval (pts m) * (g i).eval (pts m)) →
      ∀ i j, f i * g j = f j * g i) ∧
    -- (2) Finite transcendence-degree persistence induction
    (∀ (V : ℕ → Type*) (k : ℕ → ℕ)
      (spec : ∀ e, Fin (k e) → V (e + 1) → V e),
      Finite (V 0) →
      (∀ e (x y : V (e + 1)), (∀ i, spec e i x = spec e i y) → x = y) →
      ∀ e : ℕ, Finite (V e)) ∧
    -- (3) Non-normal finite-unramified descent combinatorics
    (∀ (α β : Type*) (D : β → Type*) (p : α → β) (desc : ∀ x : α, D (p x)),
      Finite β → (∀ b : β, Finite (D b)) →
      (∀ x y : α, ∀ h : p x = p y, (h ▸ desc x) = desc y → x = y) →
      Finite α) := by
  refine ⟨?_, ?_, ?_⟩
  · intro K _ N d f g pts hinj hf hg heval i j
    classical
    let h : Polynomial K := f i * g j - f j * g i
    have hdeg : h.natDegree ≤ 2 * d := by
      have h1 : (f i * g j).natDegree ≤ 2 * d := by
        calc
          (f i * g j).natDegree ≤ (f i).natDegree + (g j).natDegree := Polynomial.natDegree_mul_le
          _ ≤ d + d := Nat.add_le_add (hf i) (hg j)
          _ = 2 * d := by omega
      have h2 : (f j * g i).natDegree ≤ 2 * d := by
        calc
          (f j * g i).natDegree ≤ (f j).natDegree + (g i).natDegree := Polynomial.natDegree_mul_le
          _ ≤ d + d := Nat.add_le_add (hf j) (hg i)
          _ = 2 * d := by omega
      exact le_trans (Polynomial.natDegree_sub_le _ _) (max_le h1 h2)
    have hh : h = 0 := by
      by_contra hne
      let S : Finset K := Finset.image pts Finset.univ
      have hScard : S.card = 2 * d + 1 := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
      have hsub : S.val ⊆ h.roots := by
        intro x hx
        rw [Finset.mem_val, Finset.mem_image] at hx
        rcases hx with ⟨m, _, rfl⟩
        rw [Polynomial.mem_roots hne, Polynomial.IsRoot.def]
        simp only [h, Polynomial.eval_sub, Polynomial.eval_mul]
        exact sub_eq_zero.mpr (heval i j m)
      have hle1 : S.card ≤ h.roots.card := by
        have hnodup : S.val.Nodup := S.nodup
        exact Multiset.card_le_card (Multiset.le_iff_subset hnodup |>.mpr hsub)
      have hle2 : h.roots.card ≤ h.natDegree := Polynomial.card_roots' h
      omega
    exact sub_eq_zero.mp hh
  · intro V k spec h0 hsep e
    induction e with
    | zero => exact h0
    | succ e ih =>
        have : Finite (V e) := ih
        have hinj : Function.Injective (fun x : V (e + 1) => fun i : Fin (k e) => spec e i x) := by
          intro x y hxy
          exact hsep e x y (fun i => congrFun hxy i)
        exact Finite.of_injective _ hinj
  · intro α β D p desc hβ hD hsep
    have : Finite β := hβ
    have : ∀ b, Finite (D b) := hD
    have hinj : Function.Injective (fun x : α => (⟨p x, desc x⟩ : Σ b : β, D b)) := by
      intro x y hxy
      have hp : p x = p y := congrArg Sigma.fst hxy
      have hd : (hp ▸ desc x) = desc y := eqRec_of_heq hp (Sigma.ext_iff.mp hxy).2
      exact hsep x y hp hd
    exact Finite.of_injective _ hinj

end GeneralShafarevich
