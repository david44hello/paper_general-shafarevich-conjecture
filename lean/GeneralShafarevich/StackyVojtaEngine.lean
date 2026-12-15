/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib
public import GeneralShafarevich.Core

/-!
# Stacky Truncated Vojta Arithmetic Engine (Sections 3 & 4.2)

Proves `sec3_stacky_vojta_cancellation_and_wild_ramification` unconditionally:
1. Truncated counting comparison (Eq. (3.6));
2. Local and global wild-ramification discriminant bounds (Eq. (3.10));
3. Riemann--Hurwitz `h_R` cancellation (Theorem 3.1 Step 6, Eqs. (3.1)--(3.2));
4. Kodaira--Vojta half-tolerance step and Noetherian height-bound combination
   (Eqs. (4.1)--(4.4), allowing negative heights via `d(F) ≥ 0, C ≥ 0`).
-/

@[expose] public section

namespace GeneralShafarevich

open scoped BigOperators

section StackyVojtaHelpers

/-- Local wild-ramification bound:
`e_wv - 1 + e_wv * e_vp * v_p(e_wv) ≤ e_wv * e_vp * (1 + log D_pi / log p)`. -/
private lemma sv_wild_ram_local (p e_wv e_vp D_pi : ℕ)
    (hp : Nat.Prime p) (he1 : 1 ≤ e_wv) (he2 : 1 ≤ e_vp) (hle : e_wv ≤ D_pi) :
    ((e_wv - 1 + e_wv * e_vp * padicValNat p e_wv : ℕ) : ℝ) ≤
      (e_wv : ℝ) * (e_vp : ℝ) * (1 + Real.log (D_pi : ℝ) / Real.log (p : ℝ)) := by
  have hp2 : 2 ≤ p := hp.two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (show 1 < p by omega)
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos hp_gt1
  have hv_le : (padicValNat p e_wv : ℝ) ≤ Real.log (D_pi : ℝ) / Real.log (p : ℝ) := by
    have hdvd : p ^ padicValNat p e_wv ∣ e_wv := pow_padicValNat_dvd
    have hpow_le_nat : p ^ padicValNat p e_wv ≤ D_pi :=
      le_trans (Nat.le_of_dvd (by omega) hdvd) hle
    have hpow_le : ((p : ℝ) ^ padicValNat p e_wv) ≤ (D_pi : ℝ) := by
      exact_mod_cast hpow_le_nat
    have hlog : Real.log ((p : ℝ) ^ padicValNat p e_wv) ≤ Real.log (D_pi : ℝ) :=
      Real.log_le_log (pow_pos hp_pos _) hpow_le
    rw [Real.log_pow] at hlog
    exact (le_div_iff₀ hlogp_pos).mpr hlog
  have hcast : ((e_wv - 1 + e_wv * e_vp * padicValNat p e_wv : ℕ) : ℝ) =
      ((e_wv - 1 : ℕ) : ℝ) + (e_wv : ℝ) * (e_vp : ℝ) * (padicValNat p e_wv : ℝ) := by
    push_cast; ring
  rw [hcast]
  have h1 : ((e_wv - 1 : ℕ) : ℝ) ≤ (e_wv : ℝ) * (e_vp : ℝ) := by
    have hnat : e_wv - 1 ≤ e_wv * e_vp := by
      have hmul : e_wv ≤ e_wv * e_vp := Nat.le_mul_of_pos_right e_wv (by omega)
      omega
    exact_mod_cast hnat
  have h2 : (e_wv : ℝ) * (e_vp : ℝ) * (padicValNat p e_wv : ℝ) ≤
      (e_wv : ℝ) * (e_vp : ℝ) * (Real.log (D_pi : ℝ) / Real.log (p : ℝ)) :=
    mul_le_mul_of_nonneg_left hv_le (by positivity)
  linarith

end StackyVojtaHelpers

/-- **5. Unconditional Section 3 & Section 4.2 Arithmetic Engine (Truncated Counting Comparison,
Wild-Ramification Discriminant Bound Eq. (3.10), Riemann--Hurwitz `h_R` Cancellation, and
Noetherian Height-Bound Induction Step).** -/
theorem sec3_stacky_vojta_cancellation_and_wild_ramification :
    -- (1) Truncated counting comparison (Eq. (3.6)): ∑_{w|v} f_{w/v} ≤ [L:F]
    (∀ (ι : Type*) (s : Finset ι) (e f : ι → ℕ) (degLF degFQ : ℕ) (logkv : ℝ),
      1 ≤ degLF → 1 ≤ degFQ → 0 ≤ logkv →
      (∀ w ∈ s, 1 ≤ e w) →
      (∑ w ∈ s, e w * f w) = degLF →
      (1 / ((degLF * degFQ : ℕ) : ℝ)) * (∑ w ∈ s, (f w : ℝ) * logkv) ≤
        (1 / (degFQ : ℝ)) * logkv) ∧
    -- (2) Wild-ramification local inequality & global sum bound (Eq. (3.10))
    (∀ (p e_wv e_vp D_pi : ℕ),
      Nat.Prime p → 1 ≤ e_wv → 1 ≤ e_vp → e_wv ≤ D_pi →
      ((e_wv - 1 + e_wv * e_vp * padicValNat p e_wv : ℕ) : ℝ) ≤
        (e_wv : ℝ) * (e_vp : ℝ) * (1 + Real.log (D_pi : ℝ) / Real.log (p : ℝ))) ∧
    (∀ (P : Finset ℕ) (D_pi degLF degFQ : ℕ)
      (V : ℕ → Finset ℕ) (W : ℕ → ℕ → Finset ℕ)
      (e_vp f_vp : ℕ → ℕ → ℕ) (e_wv f_wv ordD : ℕ → ℕ → ℕ → ℕ),
      1 ≤ D_pi → 1 ≤ degLF → 1 ≤ degFQ →
      (∀ p ∈ P, Nat.Prime p) →
      (∀ p ∈ P, (∑ v ∈ V p, e_vp p v * f_vp p v) = degFQ) →
      (∀ p ∈ P, ∀ v ∈ V p, 1 ≤ e_vp p v ∧ (∑ w ∈ W p v, e_wv p v w * f_wv p v w) = degLF) →
      (∀ p ∈ P, ∀ v ∈ V p, ∀ w ∈ W p v,
        1 ≤ e_wv p v w ∧ e_wv p v w ≤ D_pi ∧
        ordD p v w ≤ e_wv p v w - 1 + e_wv p v w * e_vp p v * padicValNat p (e_wv p v w)) →
      (1 / ((degLF * degFQ : ℕ) : ℝ)) *
        (∑ p ∈ P, ∑ v ∈ V p, ∑ w ∈ W p v,
          (ordD p v w : ℝ) * ((f_wv p v w * f_vp p v : ℕ) : ℝ) * Real.log (p : ℝ)) ≤
        ∑ p ∈ P, (1 + Real.log (D_pi : ℝ) / Real.log (p : ℝ)) * Real.log (p : ℝ)) ∧
    -- (3) Riemann--Hurwitz h_R cancellation (Theorem 3.1 Step 6, Eqs. (3.1)--(3.2))
    (∀ (hKD_X hKD_Y hR hH hB dF dL N_X N_Y ε C1 C2 C_rh C_hb : ℝ),
      0 < ε →
      hKD_Y ≤ dL + N_Y + ε * hB + C1 →
      hKD_X + hR ≤ hKD_Y + C_rh →
      hB ≤ hH + C_hb →
      dL - dF ≤ hR + C2 →
      N_Y ≤ N_X →
      hKD_X ≤ dF + N_X + ε * hH + (C1 + C2 + C_rh + ε * C_hb)) ∧
    -- (4) Kodaira + Vojta half-tolerance algebraic step & Noetherian induction combine (Eqs. (4.1)--(4.4))
    (∀ (k m : ℕ) (hKD hH dF C_E C_1 : ℝ),
      1 ≤ k → 1 ≤ m →
      (1 / ((k * m : ℕ) : ℝ)) * hH - C_E ≤ hKD →
      hKD ≤ dF + (1 / ((2 * k * m : ℕ) : ℝ)) * hH + C_1 →
      (1 / ((2 * k * m : ℕ) : ℝ)) * hH ≤ dF + (C_1 + C_E)) ∧
    (∀ (α : Type*) (p : α → Prop) (h d : α → ℝ) (c1 c2 C1 C2 : ℝ),
      0 < c1 → 0 < c2 → 0 ≤ C1 → 0 ≤ C2 →
      (∀ x, 0 ≤ d x) →
      (∀ x, p x → c1 * h x ≤ d x + C1) →
      (∀ x, ¬ p x → c2 * h x ≤ d x + C2) →
      0 < min c1 c2 ∧ 0 ≤ max C1 C2 ∧ ∀ x, min c1 c2 * h x ≤ d x + max C1 C2) := by
  refine ⟨?_, sv_wild_ram_local, ?_, ?_, ?_, ?_⟩
  · -- (1) Truncated counting comparison
    intro ι s e f degLF degFQ logkv hLF hFQ hlog he hsum
    have hsum_f : (∑ w ∈ s, (f w : ℝ)) ≤ (degLF : ℝ) := by
      have hnat : ∑ w ∈ s, f w ≤ degLF := by
        rw [← hsum]
        refine Finset.sum_le_sum fun w hw => ?_
        exact Nat.le_mul_of_pos_left (f w) (he w hw)
      exact_mod_cast hnat
    have hLF_pos : (0 : ℝ) < (degLF : ℝ) := by exact_mod_cast hLF
    have hFQ_pos : (0 : ℝ) < (degFQ : ℝ) := by exact_mod_cast hFQ
    rw [← Finset.sum_mul]
    have hmul : (∑ w ∈ s, (f w : ℝ)) * logkv ≤ (degLF : ℝ) * logkv :=
      mul_le_mul_of_nonneg_right hsum_f hlog
    calc (1 / ((degLF * degFQ : ℕ) : ℝ)) * ((∑ w ∈ s, (f w : ℝ)) * logkv)
        ≤ (1 / ((degLF * degFQ : ℕ) : ℝ)) * ((degLF : ℝ) * logkv) :=
            mul_le_mul_of_nonneg_left hmul (by positivity)
      _ = (1 / (degFQ : ℝ)) * logkv := by
            push_cast
            field_simp [ne_of_gt hLF_pos, ne_of_gt hFQ_pos]
  · -- (2b) Global wild-ramification sum bound
    intro P D_pi degLF degFQ V W e_vp f_vp e_wv f_wv ordD hD hLF hFQ hprime hsumV hsumW hord
    have hLF_pos : (0 : ℝ) < (degLF : ℝ) := by exact_mod_cast hLF
    have hFQ_pos : (0 : ℝ) < (degFQ : ℝ) := by exact_mod_cast hFQ
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    have hprime_p := hprime p hp
    have hlogp_nn : 0 ≤ Real.log (p : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ p by have := hprime_p.two_le; omega))
    have hinner :
        ∑ v ∈ V p, ∑ w ∈ W p v,
          (ordD p v w : ℝ) * ((f_wv p v w * f_vp p v : ℕ) : ℝ) * Real.log (p : ℝ) ≤
        ((degLF * degFQ : ℕ) : ℝ) *
          ((1 + Real.log (D_pi : ℝ) / Real.log (p : ℝ)) * Real.log (p : ℝ)) := by
      have hterm : ∀ v ∈ V p, ∀ w ∈ W p v,
          (ordD p v w : ℝ) * ((f_wv p v w * f_vp p v : ℕ) : ℝ) * Real.log (p : ℝ) ≤
          ((e_wv p v w * f_wv p v w : ℕ) : ℝ) * ((e_vp p v * f_vp p v : ℕ) : ℝ) *
            ((1 + Real.log (D_pi : ℝ) / Real.log (p : ℝ)) * Real.log (p : ℝ)) := by
        intro v hv w hw
        obtain ⟨he_vp_pos, _⟩ := hsumW p hp v hv
        obtain ⟨he_wv_pos, he_wv_le, hord_le⟩ := hord p hp v hv w hw
        have hloc := sv_wild_ram_local p (e_wv p v w) (e_vp p v) D_pi hprime_p
          he_wv_pos he_vp_pos he_wv_le
        have hord_r : (ordD p v w : ℝ) ≤
            (e_wv p v w : ℝ) * (e_vp p v : ℝ) * (1 + Real.log (D_pi : ℝ) / Real.log (p : ℝ)) :=
          le_trans (by exact_mod_cast hord_le) hloc
        have hmul := mul_le_mul_of_nonneg_right hord_r
          (mul_nonneg (Nat.cast_nonneg (f_wv p v w * f_vp p v)) hlogp_nn)
        calc (ordD p v w : ℝ) * ((f_wv p v w * f_vp p v : ℕ) : ℝ) * Real.log (p : ℝ)
            = (ordD p v w : ℝ) * (((f_wv p v w * f_vp p v : ℕ) : ℝ) * Real.log (p : ℝ)) := by ring
          _ ≤ ((e_wv p v w : ℝ) * (e_vp p v : ℝ) * (1 + Real.log (D_pi : ℝ) / Real.log (p : ℝ))) *
                (((f_wv p v w * f_vp p v : ℕ) : ℝ) * Real.log (p : ℝ)) := hmul
          _ = ((e_wv p v w * f_wv p v w : ℕ) : ℝ) * ((e_vp p v * f_vp p v : ℕ) : ℝ) *
                ((1 + Real.log (D_pi : ℝ) / Real.log (p : ℝ)) * Real.log (p : ℝ)) := by
              push_cast; ring
      calc ∑ v ∈ V p, ∑ w ∈ W p v,
            (ordD p v w : ℝ) * ((f_wv p v w * f_vp p v : ℕ) : ℝ) * Real.log (p : ℝ)
          ≤ ∑ v ∈ V p, ∑ w ∈ W p v,
              ((e_wv p v w * f_wv p v w : ℕ) : ℝ) * ((e_vp p v * f_vp p v : ℕ) : ℝ) *
                ((1 + Real.log (D_pi : ℝ) / Real.log (p : ℝ)) * Real.log (p : ℝ)) :=
              Finset.sum_le_sum fun v hv => Finset.sum_le_sum fun w hw => hterm v hv w hw
        _ = ∑ v ∈ V p, (degLF : ℝ) * ((e_vp p v * f_vp p v : ℕ) : ℝ) *
              ((1 + Real.log (D_pi : ℝ) / Real.log (p : ℝ)) * Real.log (p : ℝ)) := by
              refine Finset.sum_congr rfl fun v hv => ?_
              have hsw : (∑ w ∈ W p v, ((e_wv p v w * f_wv p v w : ℕ) : ℝ)) = (degLF : ℝ) := by
                exact_mod_cast (hsumW p hp v hv).2
              simp_rw [← Finset.sum_mul, hsw]
        _ = (degLF : ℝ) * (degFQ : ℝ) *
              ((1 + Real.log (D_pi : ℝ) / Real.log (p : ℝ)) * Real.log (p : ℝ)) := by
              have hsv : (∑ v ∈ V p, ((e_vp p v * f_vp p v : ℕ) : ℝ)) = (degFQ : ℝ) := by
                exact_mod_cast hsumV p hp
              rw [← Finset.sum_mul, ← Finset.mul_sum, hsv]
        _ = ((degLF * degFQ : ℕ) : ℝ) *
              ((1 + Real.log (D_pi : ℝ) / Real.log (p : ℝ)) * Real.log (p : ℝ)) := by
              push_cast; ring
    calc (1 / ((degLF * degFQ : ℕ) : ℝ)) *
          (∑ v ∈ V p, ∑ w ∈ W p v,
            (ordD p v w : ℝ) * ((f_wv p v w * f_vp p v : ℕ) : ℝ) * Real.log (p : ℝ))
        ≤ (1 / ((degLF * degFQ : ℕ) : ℝ)) *
            (((degLF * degFQ : ℕ) : ℝ) *
              ((1 + Real.log (D_pi : ℝ) / Real.log (p : ℝ)) * Real.log (p : ℝ))) :=
            mul_le_mul_of_nonneg_left hinner (by positivity)
      _ = (1 + Real.log (D_pi : ℝ) / Real.log (p : ℝ)) * Real.log (p : ℝ) := by
            have hne : ((degLF * degFQ : ℕ) : ℝ) ≠ 0 := by positivity
            field_simp [hne]
  · -- (3) Riemann--Hurwitz h_R cancellation
    intro hKD_X hKD_Y hR hH hB dF dL N_X N_Y ε C1 C2 C_rh C_hb hε h1 h2 h3 h4 h5
    have hεB : ε * hB ≤ ε * (hH + C_hb) := mul_le_mul_of_nonneg_left h3 (le_of_lt hε)
    linarith
  · -- (4a) Kodaira + Vojta half-tolerance step
    intro k m hKD hH dF C_E C_1 hk hm h1 h2
    have hkm_pos : (0 : ℝ) < (k : ℝ) * (m : ℝ) := by
      have hk' : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      have hm' : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      positivity
    have hhalf : (1 / ((k * m : ℕ) : ℝ)) * hH =
        2 * ((1 / ((2 * k * m : ℕ) : ℝ)) * hH) := by
      push_cast
      have hne : (k : ℝ) * (m : ℝ) ≠ 0 := ne_of_gt hkm_pos
      field_simp [hne]
    linarith
  · -- (4b) Noetherian height-bound combine (arbitrary possibly negative h x)
    intro α p h d c1 c2 C1 C2 hc1 hc2 hC1 hC2 hd hp1 hp2
    refine ⟨lt_min hc1 hc2, le_max_of_le_left hC1, fun x => ?_⟩
    by_cases hh : 0 ≤ h x
    · by_cases hpx : p x
      · calc min c1 c2 * h x ≤ c1 * h x := mul_le_mul_of_nonneg_right (min_le_left c1 c2) hh
          _ ≤ d x + C1 := hp1 x hpx
          _ ≤ d x + max C1 C2 := by linarith [le_max_left C1 C2]
      · calc min c1 c2 * h x ≤ c2 * h x := mul_le_mul_of_nonneg_right (min_le_right c1 c2) hh
          _ ≤ d x + C2 := hp2 x hpx
          _ ≤ d x + max C1 C2 := by linarith [le_max_right C1 C2]
    · push Not at hh
      have hneg : min c1 c2 * h x ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (le_of_lt (lt_min hc1 hc2)) (le_of_lt hh)
      linarith [hd x, le_max_left C1 C2]

end GeneralShafarevich
