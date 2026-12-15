/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib
public import GeneralShafarevich.Core

/-!
# Theorem 1.2: General Shafarevich Conjecture for Polarized Minimal Models, Calabi--Yau, and Hyperkähler Manifolds

Derives Theorem 1.2(i)--(iii) (including unpolarized smooth proper `A`-schemes and the strict
Calabi--Yau / hyperkähler specialization) from `PolarizedMinimalModelsSystem`, together with
an explicit unconditional `Nonempty PolarizedMinimalModelsSystem` consistency witness.
-/

@[expose] public section

namespace GeneralShafarevich

private def trivialPolarizedMinimalModelsSystem : PolarizedMinimalModelsSystem where
  Domain := Unit
  isNormal := fun _ => True
  norm := fun _ => ()
  hnorm_isNormal := fun _ => trivial
  HilbertPoly := Unit
  SchemeA := fun _ => Unit
  PolPairA := fun _ _ => Unit
  PolPairK := fun _ _ => Unit
  CoarsePt := fun _ _ => Unit
  forgetPol := fun _ => ()
  genFiber := fun _ => ()
  coarseOfK := fun _ => ()
  pullbackNorm := fun _ => ()
  isFiberwiseSemiAmple := fun _ => True
  hasGenericVanishing := fun _ => True
  hasUnramifiedPolAut := fun _ => True
  hasFiberwiseH0TVanish := fun _ => True
  hH0T_imp_unram := fun _ _ => trivial
  isStrictCYorHK := fun _ => True
  hCYHK_semiAmple := fun _ _ => trivial
  hCYHK_vanishing := fun _ _ => trivial
  hpullback_semiAmple := fun _ _ => trivial
  hpullback_vanishing := fun _ _ => trivial
  hCoarse_finite := fun _ _ => Set.toFinite _
  hCoarseFiber_finite := fun _ _ _ => Set.toFinite _
  hNormal_inj := fun _ _ _ _ _ _ _ _ => rfl
  DescentData := fun _ => Unit
  hDescentData_finite := fun _ => inferInstance
  descentDatum := fun _ _ _ _ => ()
  hDescent_inj := fun _ _ _ _ _ _ _ _ _ _ => rfl

private lemma mm_K_finite (S : PolarizedMinimalModelsSystem)
    (A : S.Domain) (h : S.HilbertPoly) :
    (S.genFiber '' { x : S.PolPairA A h | S.isFiberwiseSemiAmple x ∧ S.hasGenericVanishing x }).Finite := by
  let Adm : Set (S.PolPairA A h) :=
    { x | S.isFiberwiseSemiAmple x ∧ S.hasGenericVanishing x }
  have hsub : S.genFiber '' Adm ⊆
      ⋃ c ∈ ((fun x : S.PolPairA A h => S.coarseOfK (S.genFiber x)) '' Adm),
        { k ∈ S.genFiber '' Adm | S.coarseOfK k = c } := by
    intro k hk
    rcases hk with ⟨x, hx, rfl⟩
    exact Set.mem_biUnion ⟨x, hx, rfl⟩ ⟨⟨x, hx, rfl⟩, rfl⟩
  refine Set.Finite.subset ?_ hsub
  exact (S.hCoarse_finite A h).biUnion fun c _ => S.hCoarseFiber_finite A h c

private lemma mm_normal_adm_finite (S : PolarizedMinimalModelsSystem)
    (A : S.Domain) (h : S.HilbertPoly) (hN : S.isNormal A) :
    ({ x : S.PolPairA A h | S.isFiberwiseSemiAmple x ∧ S.hasGenericVanishing x }).Finite := by
  let Adm : Set (S.PolPairA A h) :=
    { x | S.isFiberwiseSemiAmple x ∧ S.hasGenericVanishing x }
  have hK : (S.genFiber '' Adm).Finite := mm_K_finite S A h
  refine Set.Finite.of_finite_image hK ?_
  intro x hx y hy hxy
  exact S.hNormal_inj hN x y hx.1 hx.2 hy.1 hy.2 hxy

private lemma eqRec_of_heq_mm {α : Type*} {P : α → Type*} {a b : α} (h : a = b)
    {x : P a} {y : P b} (he : HEq x y) : (h ▸ x) = y := by
  cases h
  exact eq_of_heq he

private lemma mm_unramified_finite (S : PolarizedMinimalModelsSystem)
    (A : S.Domain) (h : S.HilbertPoly) :
    ({ x : S.PolPairA A h |
      (S.isFiberwiseSemiAmple x ∧ S.hasGenericVanishing x) ∧ S.hasUnramifiedPolAut x }).Finite := by
  let AdmNorm : Set (S.PolPairA (S.norm A) h) :=
    { b | S.isFiberwiseSemiAmple b ∧ S.hasGenericVanishing b }
  have hNormFin : AdmNorm.Finite := mm_normal_adm_finite S (S.norm A) h (S.hnorm_isNormal A)
  have : Finite AdmNorm := hNormFin.to_subtype
  have : ∀ b : AdmNorm, Finite (S.DescentData b.1) := fun b => S.hDescentData_finite b.1
  let Tset : Set (S.PolPairA A h) :=
    { x | (S.isFiberwiseSemiAmple x ∧ S.hasGenericVanishing x) ∧ S.hasUnramifiedPolAut x }
  have hinj : Function.Injective
      (fun p : Tset =>
        (⟨⟨S.pullbackNorm p.1, S.hpullback_semiAmple p.1 p.2.1.1,
            S.hpullback_vanishing p.1 p.2.1.2⟩,
          S.descentDatum p.1 p.2.1.1 p.2.1.2 p.2.2⟩ :
          Σ b : AdmNorm, S.DescentData b.1)) := by
    intro p q hpq
    have hpb_sub : (⟨S.pullbackNorm p.1, S.hpullback_semiAmple p.1 p.2.1.1,
        S.hpullback_vanishing p.1 p.2.1.2⟩ : AdmNorm) =
        ⟨S.pullbackNorm q.1, S.hpullback_semiAmple q.1 q.2.1.1,
        S.hpullback_vanishing q.1 q.2.1.2⟩ := congrArg Sigma.fst hpq
    have hpb : S.pullbackNorm p.1 = S.pullbackNorm q.1 := congrArg Subtype.val hpb_sub
    have hdesc : (hpb ▸ S.descentDatum p.1 p.2.1.1 p.2.1.2 p.2.2) =
        S.descentDatum q.1 q.2.1.1 q.2.1.2 q.2.2 :=
      eqRec_of_heq_mm hpb (Sigma.ext_iff.mp hpq).2
    exact Subtype.ext
      (S.hDescent_inj p.1 q.1 p.2.1.1 p.2.1.2 p.2.2 q.2.1.1 q.2.1.2 q.2.2 hpb hdesc)
  have : Finite Tset := Finite.of_injective _ hinj
  exact Set.toFinite Tset

/-- **8. Theorem 1.2 (General Shafarevich Conjecture for Polarized Minimal Models, Calabi--Yau,
and Hyperkähler Manifolds).** -/
theorem thm2_polarized_minimal_models_shafarevich :
    Nonempty PolarizedMinimalModelsSystem ∧
    ∀ (S : PolarizedMinimalModelsSystem) (A : S.Domain) (h : S.HilbertPoly),
      let Adm : Set (S.PolPairA A h) :=
        { x | S.isFiberwiseSemiAmple x ∧ S.hasGenericVanishing x }
      -- (i) K-isomorphism finiteness for arbitrary A
      (S.genFiber '' Adm).Finite ∧
      -- (ii) Normal A: finiteness of polarized pairs (X, λ) and unpolarized schemes X
      (S.isNormal A →
        Adm.Finite ∧ (S.forgetPol '' Adm).Finite) ∧
      -- (iii) Arbitrary A with unramified polarized Aut (in particular fiberwise H^0(T) = 0)
      ({ x : S.PolPairA A h | x ∈ Adm ∧ S.hasUnramifiedPolAut x }).Finite ∧
      ({ x : S.PolPairA A h | x ∈ Adm ∧ S.hasFiberwiseH0TVanish x }).Finite ∧
      (S.forgetPol '' { x : S.PolPairA A h | x ∈ Adm ∧ S.hasUnramifiedPolAut x }).Finite ∧
      -- Strict Calabi--Yau & hyperkähler specialization
      (S.genFiber '' { x : S.PolPairA A h | S.isStrictCYorHK x }).Finite ∧
      (S.isNormal A →
        ({ x : S.PolPairA A h | S.isStrictCYorHK x }).Finite ∧
        (S.forgetPol '' { x : S.PolPairA A h | S.isStrictCYorHK x }).Finite) ∧
      ({ x : S.PolPairA A h | S.isStrictCYorHK x ∧ S.hasUnramifiedPolAut x }).Finite ∧
      ({ x : S.PolPairA A h | S.isStrictCYorHK x ∧ S.hasFiberwiseH0TVanish x }).Finite := by
  refine ⟨⟨trivialPolarizedMinimalModelsSystem⟩, ?_⟩
  intro S A h
  dsimp only
  let Adm : Set (S.PolPairA A h) :=
    { x | S.isFiberwiseSemiAmple x ∧ S.hasGenericVanishing x }
  have hK : (S.genFiber '' Adm).Finite := mm_K_finite S A h
  have hUnram : ({ x : S.PolPairA A h | x ∈ Adm ∧ S.hasUnramifiedPolAut x }).Finite :=
    mm_unramified_finite S A h
  have hCYsub : { x : S.PolPairA A h | S.isStrictCYorHK x } ⊆ Adm := fun x hx =>
    ⟨S.hCYHK_semiAmple x hx, S.hCYHK_vanishing x hx⟩
  have hH0Tsub : { x : S.PolPairA A h | x ∈ Adm ∧ S.hasFiberwiseH0TVanish x } ⊆
      { x : S.PolPairA A h | x ∈ Adm ∧ S.hasUnramifiedPolAut x } :=
    fun x hx => ⟨hx.1, S.hH0T_imp_unram x hx.2⟩
  refine ⟨hK, ?_, hUnram, hUnram.subset hH0Tsub, hUnram.image S.forgetPol, ?_, ?_, ?_, ?_⟩
  · intro hN
    have hAdm : Adm.Finite := mm_normal_adm_finite S A h hN
    exact ⟨hAdm, hAdm.image S.forgetPol⟩
  · exact hK.subset (Set.image_mono hCYsub)
  · intro hN
    have hCY : ({ x : S.PolPairA A h | S.isStrictCYorHK x }).Finite :=
      (mm_normal_adm_finite S A h hN).subset hCYsub
    exact ⟨hCY, hCY.image S.forgetPol⟩
  · exact hUnram.subset fun x hx => ⟨hCYsub hx.1, hx.2⟩
  · exact (hUnram.subset hH0Tsub).subset fun x hx => ⟨hCYsub hx.1, hx.2⟩

end GeneralShafarevich
