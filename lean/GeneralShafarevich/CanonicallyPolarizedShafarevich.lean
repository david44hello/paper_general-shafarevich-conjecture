/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib
public import GeneralShafarevich.Core

/-!
# Theorem 1.1: General Shafarevich Conjecture for Canonically Polarized Varieties

Derives Theorem 1.1(a)(i)--(iii) and Theorem 1.1(b) (bounded dimension `n ≥ 1` and canonical
volume `K_X^n ≤ V`) from `CanonicallyPolarizedModuliSystem`, together with an explicit
unconditional `Nonempty CanonicallyPolarizedModuliSystem` consistency witness.
-/

@[expose] public section

namespace GeneralShafarevich

private def trivialCanonicallyPolarizedModuliSystem : CanonicallyPolarizedModuliSystem where
  Domain := Unit
  isNormal := fun _ => True
  norm := fun _ => ()
  hnorm_isNormal := fun _ => trivial
  HilbertPoly := Unit
  polyDeg := fun _ => 1
  polyVol := fun _ => 1
  hpolyVol_pos := fun _ => le_refl 1
  ModelA := fun _ _ => Unit
  ModelK := fun _ _ => Unit
  CoarsePt := fun _ _ => Unit
  genFiber := fun _ => ()
  coarseOfK := fun _ => ()
  pullbackNorm := fun _ => ()
  hasUnramifiedAut := fun _ => True
  hCoarse_finite := fun _ _ => Set.toFinite _
  hCoarseFiber_finite := fun _ _ _ => Set.toFinite _
  hNormal_inj := fun _ _ _ _ => rfl
  DescentData := fun _ => Unit
  hDescentData_finite := fun _ => inferInstance
  descentDatum := fun _ _ => ()
  hDescent_inj := fun _ _ _ _ _ _ => rfl
  hHMX_finite := fun _ _ _ _ => Set.toFinite _

private lemma cp_range_genFiber_finite (S : CanonicallyPolarizedModuliSystem)
    (A : S.Domain) (h : S.HilbertPoly) :
    (Set.range (@S.genFiber A h)).Finite := by
  have hsub : Set.range (@S.genFiber A h) ⊆
      ⋃ c ∈ Set.range (fun x : S.ModelA A h => S.coarseOfK (S.genFiber x)),
        { k ∈ Set.range (@S.genFiber A h) | S.coarseOfK k = c } := by
    intro k hk
    rcases hk with ⟨x, rfl⟩
    exact Set.mem_biUnion ⟨x, rfl⟩ ⟨⟨x, rfl⟩, rfl⟩
  refine Set.Finite.subset ?_ hsub
  exact (S.hCoarse_finite A h).biUnion fun c _ => S.hCoarseFiber_finite A h c

private lemma cp_normal_finite (S : CanonicallyPolarizedModuliSystem)
    (A : S.Domain) (h : S.HilbertPoly) (hN : S.isNormal A) :
    Finite (S.ModelA A h) := by
  have hfin : (Set.range (@S.genFiber A h)).Finite := cp_range_genFiber_finite S A h
  have : Finite (Set.range (@S.genFiber A h)) := hfin.to_subtype
  exact Finite.of_injective (fun x : S.ModelA A h => (⟨S.genFiber x, ⟨x, rfl⟩⟩ : Set.range (@S.genFiber A h)))
    (fun x y hxy => S.hNormal_inj hN (congrArg Subtype.val hxy))

private lemma eqRec_of_heq_cp {α : Type*} {P : α → Type*} {a b : α} (h : a = b)
    {x : P a} {y : P b} (he : HEq x y) : (h ▸ x) = y := by
  cases h
  exact eq_of_heq he

private lemma cp_unramified_finite (S : CanonicallyPolarizedModuliSystem)
    (A : S.Domain) (h : S.HilbertPoly) :
    Finite { x : S.ModelA A h // S.hasUnramifiedAut x } := by
  have : Finite (S.ModelA (S.norm A) h) := cp_normal_finite S (S.norm A) h (S.hnorm_isNormal A)
  have : ∀ b : S.ModelA (S.norm A) h, Finite (S.DescentData b) := S.hDescentData_finite
  have hinj : Function.Injective
      (fun p : { x : S.ModelA A h // S.hasUnramifiedAut x } =>
        (⟨S.pullbackNorm p.1, S.descentDatum p.1 p.2⟩ :
          Σ b : S.ModelA (S.norm A) h, S.DescentData b)) := by
    intro p q hpq
    have hpb : S.pullbackNorm p.1 = S.pullbackNorm q.1 := congrArg Sigma.fst hpq
    have hdesc : (hpb ▸ S.descentDatum p.1 p.2) = S.descentDatum q.1 q.2 :=
      eqRec_of_heq_cp hpb (Sigma.ext_iff.mp hpq).2
    exact Subtype.ext (S.hDescent_inj p.1 q.1 p.2 q.2 hpb hdesc)
  exact Finite.of_injective _ hinj

/-- **7. Theorem 1.1 (General Shafarevich Conjecture for Canonically Polarized Varieties).** -/
theorem thm1_canonically_polarized_shafarevich :
    Nonempty CanonicallyPolarizedModuliSystem ∧
    ∀ (S : CanonicallyPolarizedModuliSystem) (A : S.Domain),
      -- (a) Fixed Hilbert polynomial h
      (∀ h : S.HilbertPoly,
        (Set.range (@S.genFiber A h)).Finite ∧
        (S.isNormal A → Finite (S.ModelA A h)) ∧
        Finite { x : S.ModelA A h // S.hasUnramifiedAut x }) ∧
      -- (b) Bounded dimension n ≥ 1 and canonical volume K_X^n ≤ V
      (∀ (n : ℕ) (V : ℝ), 1 ≤ n → 0 < V →
        let Hset : Set S.HilbertPoly := { h | S.polyDeg h = n ∧ (S.polyVol h : ℝ) ≤ V }
        Hset.Finite ∧
        (∀ h ∈ Hset,
          (Set.range (@S.genFiber A h)).Finite ∧
          (S.isNormal A → Finite (S.ModelA A h)) ∧
          Finite { x : S.ModelA A h // S.hasUnramifiedAut x }) ∧
        (S.isNormal A → Finite (Σ h : Hset, S.ModelA A h.1)) ∧
        Finite (Σ h : Hset, { x : S.ModelA A h.1 // S.hasUnramifiedAut x })) := by
  refine ⟨⟨trivialCanonicallyPolarizedModuliSystem⟩, ?_⟩
  intro S A
  refine ⟨fun h => ⟨cp_range_genFiber_finite S A h, cp_normal_finite S A h,
      cp_unramified_finite S A h⟩, ?_⟩
  intro n V hn _hV
  dsimp only
  have hVol_fin : ({ v : ℕ | 1 ≤ v ∧ (v : ℝ) ≤ V }).Finite := by
    refine Set.Finite.subset (Set.finite_Iic (Nat.floor V)) ?_
    intro v hv
    exact Nat.le_floor hv.2
  have hHset_fin : ({ h : S.HilbertPoly | S.polyDeg h = n ∧ (S.polyVol h : ℝ) ≤ V }).Finite := by
    have hsub : { h : S.HilbertPoly | S.polyDeg h = n ∧ (S.polyVol h : ℝ) ≤ V } ⊆
        ⋃ v ∈ ({ v : ℕ | 1 ≤ v ∧ (v : ℝ) ≤ V }),
          { h : S.HilbertPoly | S.polyDeg h = n ∧ S.polyVol h = v } := by
      intro h hh
      exact Set.mem_biUnion ⟨S.hpolyVol_pos h, hh.2⟩ ⟨hh.1, rfl⟩
    refine Set.Finite.subset ?_ hsub
    exact hVol_fin.biUnion fun v hv => S.hHMX_finite n v hn hv.1
  have : Finite { h : S.HilbertPoly | S.polyDeg h = n ∧ (S.polyVol h : ℝ) ≤ V } :=
    hHset_fin.to_subtype
  refine ⟨hHset_fin, fun h _ => ⟨cp_range_genFiber_finite S A h, cp_normal_finite S A h,
      cp_unramified_finite S A h⟩, ?_, ?_⟩
  · intro hN
    have : ∀ h : { h : S.HilbertPoly | S.polyDeg h = n ∧ (S.polyVol h : ℝ) ≤ V },
        Finite (S.ModelA A h.1) := fun h => cp_normal_finite S A h.1 hN
    exact inferInstance
  · have : ∀ h : { h : S.HilbertPoly | S.polyDeg h = n ∧ (S.polyVol h : ℝ) ≤ V },
        Finite { x : S.ModelA A h.1 // S.hasUnramifiedAut x } :=
      fun h => cp_unramified_finite S A h.1
    exact inferInstance

end GeneralShafarevich
