-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Holland.Estimates.NormalizedPowers
import Mathlib.Tactic

/-! # Restoring the real part at the origin in Theorem 1.2 -/

@[expose] public noncomputable section
namespace Holland.Estimates
open Set

def normalizedFunction (F : ℂ → ℂ) (u : ℝ) (z : ℂ) := F z/(u:ℂ)

def normalizedCoeff (a : ℕ → ℂ) (u : ℝ) (n : ℕ) := a n/(u:ℂ)

theorem normalize_data {F : ℂ → ℂ} {a : ℕ → ℂ} (hF : Bloch F) (ht : HasTaylorCoefficients F a)
    (hp : ∀ z ∈ disc, 0 < (F z).re) :
    let u := (F 0).re
    let G := normalizedFunction F u
    Bloch G ∧ HasTaylorCoefficients G (normalizedCoeff a u) ∧ (∀ z ∈ disc, 0 < (G z).re) ∧
      (G 0).re=1 ∧ blochSemi G = blochSemi F/u := by
  let u := (F 0).re
  let G := normalizedFunction F u
  have hu : 0 < u := hp 0 (by simp [disc])
  have wt (z : ℂ) : blochWeight G z = blochWeight F z/u := by
    have hd : deriv G z = deriv F z/(u:ℂ) := deriv_div_const (c := F) (u:ℂ)
    simp only [blochWeight,hd,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hu]
    ring
  have bd (z : ℂ) (hz : z ∈ disc) : blochWeight F z ≤ blochSemi F :=
    le_csSup hF.2 ⟨z,hz,rfl⟩
  have bdG : BddAbove (blochWeight G '' disc) := by
    refine ⟨blochSemi F/u,?_⟩
    rintro _ ⟨z,hz,rfl⟩
    rw [wt]
    exact div_le_div_of_nonneg_right (bd z hz) hu.le
  have nonempty : disc.Nonempty := ⟨0,by simp [disc]⟩
  refine ⟨⟨hF.1.div_const _,bdG⟩,?_,?_,?_,?_⟩
  · intro z hz
    simpa only [normalizedCoeff,G,normalizedFunction,div_mul_eq_mul_div] using (ht z hz).div_const (u:ℂ)
  · intro z hz
    change 0 < (F z/(u:ℂ)).re
    rw [Complex.div_ofReal_re]
    exact div_pos (hp z hz) hu
  · change (F 0/(u:ℂ)).re=1
    rw [Complex.div_ofReal_re,div_self hu.ne']
  · apply le_antisymm
    · apply csSup_le (nonempty.image _)
      rintro _ ⟨z,hz,rfl⟩
      exact (wt z).le.trans (div_le_div_of_nonneg_right (bd z hz) hu.le)
    · apply (div_le_iff₀ hu).mpr
      apply csSup_le (nonempty.image _)
      rintro _ ⟨z,hz,rfl⟩
      have h := le_csSup bdG (show blochWeight G z ∈ blochWeight G '' disc from ⟨z,hz,rfl⟩)
      exact (div_le_iff₀ hu).mp ((wt z).symm.le.trans h)

theorem normalizedCoeff_norm (a : ℕ → ℂ) {u : ℝ} (hu : 0 < u) (n : ℕ) :
    ‖normalizedCoeff a u n‖ = ‖a n‖/u := by
  simp [normalizedCoeff, norm_div,Real.norm_eq_abs,abs_of_pos hu]

theorem quartic_coefficients {F : ℂ → ℂ} {a : ℕ → ℂ} (hF : Bloch F) (ht : HasTaylorCoefficients F a)
    (hp : ∀ z ∈ disc, 0 < (F z).re) :
    Summable (fun n : ℕ => ‖a (n+1)‖^4) ∧
      ∑' n : ℕ, ‖a (n+1)‖^4 ≤ 48*(blochSemi F)^2*(F 0).re^2 := by
  let u := (F 0).re
  have hu : 0 < u := hp 0 (by simp [disc])
  obtain ⟨hg,htg,hp',h0,hM⟩ := normalize_data hF ht hp
  obtain ⟨hs,h⟩ := normalized_quartic hg htg hp' h0
  rw [hM] at h
  have scale (n : ℕ) : ‖normalizedCoeff a u (n+1)‖^4*u^4 = ‖a (n+1)‖^4 := by
    rw [normalizedCoeff_norm a hu, div_pow,div_mul_cancel₀ _ (pow_ne_zero _ hu.ne')]
  refine ⟨(hs.mul_right (u^4)).congr scale, ?_⟩
  have hbound := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ u^4)
  have heq := hs.tsum_mul_right (u^4)
  change _ ≤ 48*(blochSemi F)^2*u^2
  calc
    _ = (∑' n : ℕ, ‖normalizedCoeff a u (n+1)‖^4)*u^4 := (tsum_congr (fun n => (scale n).symm)).trans heq
    _ ≤ _ := hbound
    _ = _ := by change 48*(blochSemi F/u)^2*u^4 = _; field_simp <;> ring

theorem power_coefficients {F : ℂ → ℂ} {a : ℕ → ℂ} (hF : Bloch F) (ht : HasTaylorCoefficients F a)
    (hp : ∀ z ∈ disc, 0 < (F z).re) {q : ℝ} (hq : 3 < q) :
    Summable (fun n : ℕ => ‖a (n+1)‖^q) ∧
      ∑' n : ℕ, ‖a (n+1)‖^q ≤ 2*(q-1)^2/(q-3)*(2*Real.sqrt (Real.exp 1))^q*
        (blochSemi F)^(q-2)*(F 0).re^2 := by
  let u := (F 0).re
  have hu : 0 < u := hp 0 (by simp [disc])
  have hMpos : 0 ≤ blochSemi F := by
    have hz : (0:ℂ) ∈ disc := by simp [disc]
    have hh := le_csSup hF.2 (show blochWeight F 0 ∈ blochWeight F '' disc from ⟨0,hz,rfl⟩)
    exact (by simpa [blochWeight] using norm_nonneg (deriv F 0) : 0 ≤ blochWeight F 0).trans hh
  obtain ⟨hg,htg,hp',h0,hM⟩ := normalize_data hF ht hp
  obtain ⟨hs,h⟩ := normalized_power hg htg hp' h0 hq
  rw [hM] at h
  have scale (n : ℕ) : ‖normalizedCoeff a u (n+1)‖^q*u^q = ‖a (n+1)‖^q := by
    rw [normalizedCoeff_norm a hu, Real.div_rpow (norm_nonneg _) hu.le,div_mul_cancel₀ _ (Real.rpow_pos_of_pos hu q).ne']
  refine ⟨(hs.mul_right (u^q)).congr scale, ?_⟩
  have hbound := mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hu.le q)
  let K := 2*(q-1)^2/(q-3)*(2*Real.sqrt (Real.exp 1))^q
  change _ ≤ K*(blochSemi F)^(q-2)*u^2
  calc
    _ = (∑' n : ℕ, ‖normalizedCoeff a u (n+1)‖^q)*u^q :=
      (tsum_congr (fun n => (scale n).symm)).trans (hs.tsum_mul_right _)
    _ ≤ K*(blochSemi F/u)^(q-2)*u^q := hbound
    _ = _ := by
      rw [Real.div_rpow hMpos hu.le,show u^q=u^(q-2)*u^2 by
        rw [← Real.rpow_two,← Real.rpow_add hu]; congr 1; ring]
      field_simp [(Real.rpow_pos_of_pos hu (q-2)).ne']

end Holland.Estimates
