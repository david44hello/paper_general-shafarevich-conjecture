/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib
public import GeneralShafarevich.Core

/-!
# Complete Intersections, Quasi-Finite Period Maps, and Bounded-Degree Heights (Theorem 1.3)

Proves `thm3_complete_intersections_period_maps_and_heights` from
`CompleteIntersectionAndPeriodSystem`, together with an unconditional `Nonempty` consistency
witness:
- Theorem 1.3(ii): finiteness for separated finite-type stacks with DM generic fiber and
  quasi-finite period map (`K`-finiteness, normal `A`-finiteness, and non-normal unramified
  `A`-finiteness);
- Theorem 1.3(i): zero-exception finiteness for all non-quadric smooth complete intersection
  types `T` (via the 3-case split of Section 6.2 and Benoist unramifiedness);
- Theorem 1.3(iii): uniform bounded-degree linear-in-discriminant coarse moduli height
  aggregation `c * h_H(x̄) ≤ d(F) + C` over finitely many components.
-/

@[expose] public section

namespace GeneralShafarevich

open scoped BigOperators

section CompleteIntersectionsHelpers

/-- Unconditional `Nonempty` consistency witness for `CompleteIntersectionAndPeriodSystem`. -/
private def ci_witness : CompleteIntersectionAndPeriodSystem where
  Domain := PUnit
  isNormal := fun _ => True
  norm := fun _ => PUnit.unit
  hnorm_isNormal := fun _ => trivial
  inv2 := fun _ => True
  inv3 := fun _ => True
  Stack := fun _ => PUnit
  hasFiniteDiag := fun _ => True
  hasFiniteUnramifiedDiag := fun _ => True
  hUnram_imp_fin := fun _ _ => trivial
  hasQuasiFinitePeriodMap := fun _ => True
  isArithHyperbolicC := fun _ => True
  ObjA := fun _ => PUnit
  ObjK := fun _ => PUnit
  genFiber := fun _ => PUnit.unit
  pullbackStack := fun _ => PUnit.unit
  pullbackObj := fun _ => PUnit.unit
  hpullback_ah := fun _ _ => trivial
  hpullback_fin := fun _ _ => trivial
  hPeriod_imp_ah := fun _ _ => trivial
  hAH_K_finite := fun _ _ => Set.toFinite _
  hAH_normal_A_finite := fun _ _ _ _ => inferInstance
  DescentData := fun _ => PUnit
  hDescentData_finite := fun _ => inferInstance
  descentDatum := fun _ _ => PUnit.unit
  hDescent_inj := fun _ x y _ _ => Subsingleton.elim x y
  ciStack := fun _ _ => PUnit.unit
  AbstractSchemeA := fun _ => PUnit
  forgetEmbedding := fun _ => PUnit.unit
  hCI_finDiag := fun _ _ _ => trivial
  hCI_unramDiag := fun _ _ _ _ => trivial
  hCI_case1_period := fun _ _ _ _ _ => trivial
  hCI_case2_cubicSurf := fun _ _ _ => trivial
  hCI_case3_twoQuad := fun _ _ _ => trivial
  BaseSetting := PUnit
  Point := fun _ _ => PUnit
  coarseHeight := fun _ => 0
  rootDisc := fun _ => 0
  CompIdx := fun _ => PUnit
  hCompIdx_finite := fun _ => inferInstance
  pointComp := fun _ => PUnit.unit
  hComp_bound := fun _ _ _ _ => ⟨1, 0, zero_lt_one, le_rfl, fun _ _ => by norm_num⟩

/-- Non-normal finite-unramified descent finiteness for `CompleteIntersectionAndPeriodSystem`. -/
private lemma ci_finite_of_unramified (S : CompleteIntersectionAndPeriodSystem)
    {A : S.Domain} (M : S.Stack A)
    (hah : S.isArithHyperbolicC M) (hu : S.hasFiniteUnramifiedDiag M) :
    Finite (S.ObjA M) := by
  have hfinB : Finite (S.ObjA (S.pullbackStack M)) :=
    S.hAH_normal_A_finite (S.pullbackStack M) (S.hnorm_isNormal A)
      (S.hpullback_fin M (S.hUnram_imp_fin M hu)) (S.hpullback_ah M hah)
  have hdesc : ∀ b : S.ObjA (S.pullbackStack M), Finite (S.DescentData b) :=
    S.hDescentData_finite
  let f : S.ObjA M → Σ b : S.ObjA (S.pullbackStack M), S.DescentData b :=
    fun x => ⟨S.pullbackObj x, S.descentDatum hu x⟩
  have hf_inj : Function.Injective f := by
    intro x y hxy
    obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.mp hxy
    have h3 : (h1 ▸ S.descentDatum hu x) = S.descentDatum hu y := by
      refine eq_of_heq ?_
      exact (eqRec_heq h1 (S.descentDatum hu x)).trans h2
    exact S.hDescent_inj hu x y h1 h3
  exact Finite.of_injective f hf_inj

end CompleteIntersectionsHelpers

/-- **9. Theorem 1.3 (Zero-Exception Smooth Complete Intersections, Quasi-Finite Period Maps,
and Bounded-Degree Moduli Height Bounds).** -/
theorem thm3_complete_intersections_period_maps_and_heights :
    Nonempty CompleteIntersectionAndPeriodSystem ∧
    ∀ (S : CompleteIntersectionAndPeriodSystem),
      -- (ii) Quasi-finite period-map stacks
      (∀ (A : S.Domain) (M : S.Stack A),
        S.hasQuasiFinitePeriodMap M →
        (Set.range (@S.genFiber A M)).Finite ∧
        (S.isNormal A → S.hasFiniteDiag M → Finite (S.ObjA M)) ∧
        (S.hasFiniteUnramifiedDiag M → Finite (S.ObjA M))) ∧
      -- (i) All non-quadric smooth complete intersections with zero exceptions
      (∀ (A : S.Domain) (T : CompleteIntersectionType),
        IsNonQuadricCI T →
        (Set.range (@S.genFiber A (S.ciStack A T))).Finite ∧
        ((S.isNormal A ∨ BenoistUnramified T (S.inv2 A) (S.inv3 A)) →
          Finite (S.ObjA (S.ciStack A T)) ∧
          (Set.range (@S.forgetEmbedding A T)).Finite)) ∧
      -- (iii) Uniform bounded-degree coarse moduli height aggregation c h_H(x̄) ≤ d(F) + C
      -- (handles arbitrary, possibly negative coarse heights using d(F) ≥ 0 and C ≥ 0)
      (∀ (s : S.BaseSetting) (r : ℕ), 1 ≤ r →
        (∀ x : S.Point s r, 0 ≤ S.rootDisc x) →
        ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
          ∀ x : S.Point s r, c * S.coarseHeight x ≤ S.rootDisc x + C) := by
  refine ⟨⟨ci_witness⟩, fun S => ⟨?_, ?_, ?_⟩⟩
  · -- (ii) Quasi-finite period-map stacks
    intro A M hper
    have hah : S.isArithHyperbolicC M := S.hPeriod_imp_ah M hper
    refine ⟨S.hAH_K_finite M hah,
      fun hnorm hfin => S.hAH_normal_A_finite M hnorm hfin hah,
      fun hu => ci_finite_of_unramified S M hah hu⟩
  · -- (i) All non-quadric smooth complete intersections with zero exceptions
    intro A T hT
    have hah : S.isArithHyperbolicC (S.ciStack A T) := by
      by_cases hcs : IsCubicSurface T
      · exact S.hCI_case2_cubicSurf A T hcs
      · by_cases h2q : IsTwoQuadrics T
        · exact S.hCI_case3_twoQuad A T h2q
        · exact S.hPeriod_imp_ah (S.ciStack A T) (S.hCI_case1_period A T hT hcs h2q)
    refine ⟨S.hAH_K_finite (S.ciStack A T) hah, fun hcond => ?_⟩
    have hfinA : Finite (S.ObjA (S.ciStack A T)) := by
      rcases hcond with hnorm | hben
      · exact S.hAH_normal_A_finite (S.ciStack A T) hnorm (S.hCI_finDiag A T hT) hah
      · exact ci_finite_of_unramified S (S.ciStack A T) hah (S.hCI_unramDiag A T hT hben)
    exact ⟨hfinA, Set.finite_range (@S.forgetEmbedding A T)⟩
  · -- (iii) Uniform bounded-degree coarse moduli height aggregation
    intro s r hr hdisc
    have _ : Finite (S.CompIdx s) := S.hCompIdx_finite s
    let _ : Fintype (S.CompIdx s) := Fintype.ofFinite (S.CompIdx s)
    by_cases hne : (Finset.univ : Finset (S.CompIdx s)).Nonempty
    · choose c_fn C_fn hc_pos hC_nn hbound using S.hComp_bound s r hr
      let c : ℝ := Finset.univ.inf' hne c_fn
      let C : ℝ := Finset.univ.sup' hne C_fn
      have hc : 0 < c := (Finset.lt_inf'_iff hne).mpr fun ι _ => hc_pos ι
      have hC : 0 ≤ C := by
        obtain ⟨ι0, hι0⟩ := hne
        exact le_trans (hC_nn ι0) (Finset.le_sup' C_fn hι0)
      refine ⟨c, C, hc, hC, fun x => ?_⟩
      by_cases hh : 0 ≤ S.coarseHeight x
      · let ι := S.pointComp x
        have hc_le : c ≤ c_fn ι := Finset.inf'_le c_fn (Finset.mem_univ ι)
        have hC_le : C_fn ι ≤ C := Finset.le_sup' C_fn (Finset.mem_univ ι)
        calc c * S.coarseHeight x
            ≤ c_fn ι * S.coarseHeight x := mul_le_mul_of_nonneg_right hc_le hh
          _ ≤ S.rootDisc x + C_fn ι := hbound ι x rfl
          _ ≤ S.rootDisc x + C := by linarith
      · push Not at hh
        have hneg : c * S.coarseHeight x ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (le_of_lt hc) (le_of_lt hh)
        linarith [hdisc x]
    · refine ⟨1, 0, zero_lt_one, le_rfl, fun x => ?_⟩
      exact absurd ⟨S.pointComp x, Finset.mem_univ _⟩ hne

end GeneralShafarevich
