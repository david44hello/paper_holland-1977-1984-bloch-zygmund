-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Tactic

/-! # An endpoint estimate from a linear sublevel-set bound

For `p > 1`, the layer at height `0 < t ≤ 1` costs at most
`2 * (t ^ (-1 / p) - 1)`. Its integral over the unit interval is
`2 / (p - 1)`. The measure on the original space can have infinite mass.
-/

@[expose] public noncomputable section

namespace Holland.Counterexample.EndpointLayer

open MeasureTheory Set Filter
open scoped ENNReal

private theorem profile_lintegral {p : ℝ} (hp : 1 < p) :
    (∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (2 * (t ^ (-p⁻¹) - 1))) =
      ENNReal.ofReal (2 / (p - 1)) := by
  let q := -p⁻¹
  have hp₀ : 0 < p := zero_lt_one.trans hp
  have hq : -1 < q := neg_lt_neg (inv_lt_one_of_one_lt₀ hp)
  have hq₀ : q ≤ 0 := neg_nonpos.mpr (inv_nonneg.mpr hp₀.le)
  have hq₁ : 0 < q + 1 := by linarith
  have hpow : IntervalIntegrable (fun t : ℝ ↦ t ^ q) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' hq
  have hone : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 1 := intervalIntegrable_const
  have hi : IntegrableOn (fun t : ℝ ↦ 2 * (t^q - 1)) (Ioc 0 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp ((hpow.sub hone).const_mul 2)
  have hn : ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1), 0 ≤ 2 * (t^q - 1) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
    exact mul_nonneg (by norm_num) (sub_nonneg.mpr
      (Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht.1 ht.2 hq₀))
  change (∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (2 * (t ^ q - 1))) = _
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn, ← intervalIntegral.integral_of_le zero_le_one]
  apply congrArg ENNReal.ofReal
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hpow hone,
    integral_rpow (Or.inl hq), intervalIntegral.integral_const]
  have he : q + 1 = (p-1)/p := by dsimp [q]; field_simp [hp₀.ne']; ring
  rw [Real.zero_rpow hq₁.ne']
  simp only [Real.one_rpow, sub_zero, smul_eq_mul, one_mul]
  rw [he]
  field_simp [hp₀.ne', (sub_pos.mpr hp).ne']
  <;> ring

section

variable {α : Type*} [MeasurableSpace α] {ν : Measure α} {Y : α → ℝ}

private theorem inv_power_nonneg (hY : ∀ᵐ r ∂ν, 1 ≤ Y r) (p : ℝ) :
    ∀ᵐ r ∂ν, 0 ≤ 1 / (Y r)^p :=
  hY.mono fun _ hr ↦ one_div_nonneg.mpr (Real.rpow_nonneg (zero_le_one.trans hr) p)

private theorem layer_le (hY : ∀ᵐ r ∂ν, 1 ≤ Y r)
    (hsub : ∀ y : ℝ, 1 ≤ y → ν {r | Y r ≤ y} ≤ ENNReal.ofReal (2*(y-1)))
    {p : ℝ} (hp : 1 < p) {t : ℝ} (ht : t ∈ Ioc 0 1) :
    ν {r | t < 1 / (Y r)^p} ≤ ENNReal.ofReal (2 * (t ^ (-p⁻¹) - 1)) := by
  have hp₀ : 0 < p := zero_lt_one.trans hp
  have hq : -p⁻¹ < 0 := neg_lt_zero.mpr (inv_pos.mpr hp₀)
  apply le_trans _ (hsub _ (Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht.1 ht.2 hq.le))
  apply measure_mono_ae
  filter_upwards [hY] with r hr
  intro hrt
  have h : (1 / (Y r)^p) ^ (-p⁻¹) < t ^ (-p⁻¹) := Real.rpow_lt_rpow_of_neg ht.1 hrt hq
  have hid : (1 / (Y r)^p) ^ (-p⁻¹) = Y r := by
    rw [one_div, ← Real.rpow_neg (zero_le_one.trans hr), ← Real.rpow_mul (zero_le_one.trans hr),
      neg_mul_neg, mul_inv_cancel₀ hp₀.ne', Real.rpow_one]
  exact hid ▸ h.le

/-- Nonnegative integral form of the sharp endpoint bound. -/
theorem lintegral_le (hYm : Measurable Y) (hY : ∀ᵐ r ∂ν, 1 ≤ Y r)
    (hsub : ∀ y : ℝ, 1 ≤ y → ν {r | Y r ≤ y} ≤ ENNReal.ofReal (2*(y-1)))
    {ε : ℝ} (hε : 0 < ε) :
    (∫⁻ r, ENNReal.ofReal (1 / (Y r)^(1+ε)) ∂ν) ≤ ENNReal.ofReal (2/ε) := by
  let p := 1 + ε
  let f (r : α) := 1 / (Y r)^p
  let g (t : ℝ) := ENNReal.ofReal (2 * (t ^ (-p⁻¹) - 1))
  have hp : 1 < p := by dsimp [p]; linarith
  have hm : Measurable f := measurable_const.div (hYm.pow_const p)
  have hf : ∀ᵐ r ∂ν, f r ≤ 1 := hY.mono fun r hr ↦
    one_div_le_one_div_of_le zero_lt_one (Real.one_le_rpow hr (zero_lt_one.trans hp).le) |>.trans_eq one_div_one
  change (∫⁻ r, ENNReal.ofReal (f r) ∂ν) ≤ _
  calc
    _ = ∫⁻ t in Ioi (0 : ℝ), ν {r | t < f r} :=
      lintegral_eq_lintegral_meas_lt ν (inv_power_nonneg hY p) hm.aemeasurable
    _ ≤ ∫⁻ t in Ioi (0 : ℝ), (Ioc (0 : ℝ) 1).indicator g t := by
      apply setLIntegral_mono' measurableSet_Ioi
      intro t ht
      by_cases h₁ : t ≤ 1
      · have hit : t ∈ Ioc (0 : ℝ) 1 := ⟨ht, h₁⟩
        rw [indicator_of_mem hit]
        exact layer_le hY hsub hp hit
      · rw [indicator_of_notMem (show t ∉ Ioc (0 : ℝ) 1 from fun h ↦ h₁ h.2)]
        exact (measure_eq_zero_iff_ae_notMem.mpr (hf.mono fun r hr ↦
          show ¬ t < f r from not_lt.mpr (hr.trans (le_of_lt (lt_of_not_ge h₁))))).le
    _ ≤ ∫⁻ t : ℝ, (Ioc (0 : ℝ) 1).indicator g t := setLIntegral_le_lintegral _ _
    _ = ∫⁻ t in Ioc (0 : ℝ) 1, g t := lintegral_indicator measurableSet_Ioc _
    _ = ENNReal.ofReal (2/ε) := by simpa only [g, p, add_sub_cancel_left] using profile_lintegral hp

theorem integrable_and_integral_le (hYm : Measurable Y) (hY : ∀ᵐ r ∂ν, 1 ≤ Y r)
    (hsub : ∀ y : ℝ, 1 ≤ y → ν {r | Y r ≤ y} ≤ ENNReal.ofReal (2*(y-1)))
    {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun r ↦ 1 / (Y r)^(1+ε)) ν ∧ (∫ r, 1 / (Y r)^(1+ε) ∂ν) ≤ 2/ε := by
  have h := lintegral_le hYm hY hsub hε
  have hn := inv_power_nonneg hY (1+ε)
  have hm : Measurable (fun r ↦ 1 / (Y r)^(1+ε)) := measurable_const.div (hYm.pow_const _)
  have hi : Integrable (fun r ↦ 1 / (Y r)^(1+ε)) ν :=
    ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hn).mpr (h.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hi, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn] at h
  simpa only [ENNReal.toReal_ofReal (integral_nonneg_of_ae hn),
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 2/ε)] using ENNReal.toReal_mono ENNReal.ofReal_ne_top h

theorem integrable_and_integral_lt (hYm : Measurable Y) (hY : ∀ᵐ r ∂ν, 1 ≤ Y r)
    (hsub : ∀ y : ℝ, 1 ≤ y → ν {r | Y r ≤ y} ≤ ENNReal.ofReal (2*(y-1)))
    {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun r ↦ 1 / (Y r)^(1+ε)) ν ∧ (∫ r, 1 / (Y r)^(1+ε) ∂ν) < 2*(1+ε)/ε := by
  obtain ⟨hi, hle⟩ := integrable_and_integral_le hYm hY hsub hε
  exact ⟨hi, hle.trans_lt ((div_lt_div_iff_of_pos_right hε).mpr (by linarith))⟩

end
end Holland.Counterexample.EndpointLayer
