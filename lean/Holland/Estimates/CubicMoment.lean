-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Holland.Estimates.RadialMoment
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! # Frequency-local lower bounds for the weighted cubic kernel -/

@[expose] public noncomputable section
namespace Holland.Estimates
open MeasureTheory Set

def radiusLog (M r : ℝ) := 1+Real.log (1+M/2*Real.log ((1+r)/(1-r)))

def frequencyLog (M x : ℝ) := 1+Real.log (1+M/2*Real.log (16*x))

def cubicDensity (M p x t : ℝ) :=
  radialDensity x 3 t / (radiusLog M (Real.sqrt (Real.sqrt t)))^p

def cubicMoment (M p x : ℝ) := x^3/4 * ∫ t in (0:ℝ)..1, cubicDensity M p x t

theorem one_le_radiusLog {M r : ℝ} (hM : 0 ≤ M) (hr : r ∈ Icc 0 1) : 1 ≤ radiusLog M r := by
  rcases hr.2.eq_or_lt with he | hlt
  · simp [radiusLog,he]
  · have hf : 1 ≤ (1+r)/(1-r) := (le_div_iff₀ (sub_pos.mpr hlt)).mpr (by linarith [hr.1])
    have harg := mul_nonneg (by positivity : 0 ≤ M/2) (Real.log_nonneg hf)
    unfold radiusLog
    linarith [Real.log_nonneg (by linarith : 1 ≤ 1+M/2*Real.log ((1+r)/(1-r)))]

theorem one_le_frequencyLog {M x : ℝ} (hM : 0 ≤ M) (hx : 1 ≤ x) : 1 ≤ frequencyLog M x := by
  have harg := mul_nonneg (by positivity : 0 ≤ M/2) (Real.log_nonneg (by linarith : 1 ≤ 16*x))
  unfold frequencyLog
  linarith [Real.log_nonneg (by linarith : 1 ≤ 1+M/2*Real.log (16*x))]

theorem radiusLog_le_frequencyLog {M x t : ℝ} (hM : 0 ≤ M) (hx : 1 ≤ x) (ht : 0 ≤ t)
    (htx : t ≤ 1-1/(2*x)) :
    radiusLog M (Real.sqrt (Real.sqrt t)) ≤ frequencyLog M x := by
  let v := Real.sqrt (Real.sqrt t)
  have hx0 : 0 < x := by linarith
  have hv : 0 ≤ v := Real.sqrt_nonneg _
  have ht1 : t < 1 := by linarith [one_div_pos.mpr (by positivity : 0 < 2*x)]
  have hv2 : v^2 = Real.sqrt t := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hv4 : (v^2)^2=t := by rw [hv2,Real.sq_sqrt ht]
  have hsmall : v < 1 := by
    by_contra! hn
    have hs : 1 ≤ v^2 := by nlinarith [sq_nonneg (v-1)]
    nlinarith [sq_nonneg (v^2-1)]
  have factor : 1-t = (1-v)*((1+v)*(1+v^2)) := by rw [← hv4]; ring
  have ff : (1+v)*(1+v^2) ≤ 4 := by
    apply (mul_le_mul (by linarith : 1+v ≤ 2) (by nlinarith [sq_lt_sq' (by linarith : -1<v) hsmall] : 1+v^2≤2)
      (by positivity) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
    norm_num
  have gap := mul_le_mul_of_nonneg_left ff (sub_nonneg.mpr hsmall.le)
  rw [← factor] at gap
  have gap' : 1/(8*x) ≤ 1-v := by
    have he : 1/(8*x)=(1/(2*x))/4 := by ring
    rw [he]; linarith
  have hratio : (1+v)/(1-v) ≤ 16*x := by
    apply (div_le_iff₀ (sub_pos.mpr hsmall)).mpr
    have hh := mul_le_mul_of_nonneg_left gap' (by positivity : 0 ≤ 8*x)
    have hcancel : 8*x*(1/(8*x))=1 := by field_simp
    rw [hcancel] at hh
    nlinarith
  have hratpos : 0 < (1+v)/(1-v) := div_pos (by positivity) (sub_pos.mpr hsmall)
  have hlog := Real.log_le_log hratpos hratio
  have hratio1 : 1 ≤ (1+v)/(1-v) := (le_div_iff₀ (sub_pos.mpr hsmall)).mpr (by linarith)
  unfold radiusLog frequencyLog
  apply add_le_add (le_refl _)
  apply Real.log_le_log (by
    change 0 < 1+M/2*Real.log ((1+v)/(1-v))
    linarith [mul_nonneg (by positivity : 0 ≤ M/2) (Real.log_nonneg hratio1)])
  exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hlog (by positivity))

theorem cubicDensity_integrable {M p x : ℝ} (hM : 0 ≤ M) (hp : 0 ≤ p) (hx : 1 ≤ x) :
    IntervalIntegrable (cubicDensity M p x) volume 0 1 := by
  apply (radialDensity_integrable hx (by norm_num : (3:ℝ) ≤ 3)).mono_fun'
  · apply Measurable.aestronglyMeasurable
    unfold cubicDensity radialDensity radiusLog
    fun_prop
  · rw [uIoc_of_le zero_le_one]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have h := one_le_radiusLog hM ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr (Real.sqrt_le_one.mpr ht.2)⟩
    have hp1 := Real.one_le_rpow h hp
    have hnn := radialDensity_nonneg (x := x) (q := 3) ht
    rw [Real.norm_eq_abs,cubicDensity,abs_of_nonneg (div_nonneg hnn (zero_le_one.trans hp1))]
    exact div_le_self hnn hp1

/-- Strictly positive weight through the entire frequency window, including x=1. -/
theorem cubicMoment_gt {M p x : ℝ} (hM : 0 ≤ M) (hp : 0 ≤ p) (hx : 1 ≤ x) :
    Real.exp (-(3/2:ℝ))/(32*(frequencyLog M x)^p) < cubicMoment M p x := by
  let D := (frequencyLog M x)^p
  let a := 1-1/x
  let b := 1-1/(2*x)
  have hx0 : 0 < x := by linarith
  have ha : 0 ≤ a := sub_nonneg.mpr ((div_le_one hx0).mpr hx)
  have hab : a ≤ b := by
    dsimp [a,b]; linarith [one_div_le_one_div_of_le hx0 (by linarith : x ≤ 2*x)]
  have hb : b ≤ 1 := by dsimp [b]; linarith [one_div_pos.mpr (by positivity : 0 < 2*x)]
  have hD : 0 < D := Real.rpow_pos_of_pos (zero_lt_one.trans_le (one_le_frequencyLog hM hx)) _
  have window := radial_window_gt hx (by norm_num : (3:ℝ)≤3)
  have key : 1/(4*(2*Real.sqrt (Real.exp 1))^(3:ℝ)) = Real.exp (-(3/2:ℝ))/32 := by
    rw [← Real.exp_half,Real.mul_rpow (by norm_num) (Real.exp_pos _).le,← Real.exp_mul,
      show 1/2*(3:ℝ)=3/2 by ring,Real.exp_neg]
    norm_num
    ring
  rw [key] at window
  let density := radialDensity x 3
  have cHi := cubicDensity_integrable hM hp hx
  have rHi := radialDensity_integrable hx (by norm_num : (3:ℝ) ≤ 3)
  have hsub : uIcc a b ⊆ uIcc (0:ℝ) 1 := by rw [uIcc_of_le hab,uIcc_of_le zero_le_one]; exact Icc_subset_Icc ha hb
  have cmp : (∫ t in a..b, density t/D) ≤ ∫ t in a..b, cubicDensity M p x t := by
    apply intervalIntegral.integral_mono_on_of_le_Ioo hab ((rHi.mono_set hsub).div_const D) (cHi.mono_set hsub)
    intro t ht
    have ht0 := ha.trans_lt ht.1
    have h1 := one_le_radiusLog hM ⟨Real.sqrt_nonneg _,Real.sqrt_le_one.mpr (Real.sqrt_le_one.mpr (ht.2.le.trans hb))⟩
    exact div_le_div_of_nonneg_left (radialDensity_nonneg ⟨ht0,ht.2.le.trans hb⟩)
      (Real.rpow_pos_of_pos (zero_lt_one.trans_le h1) _)
      (Real.rpow_le_rpow (zero_le_one.trans h1) (radiusLog_le_frequencyLog hM hx ht0.le ht.2.le) hp)
  have extend := intervalIntegral.integral_mono_interval ha hab hb (f := cubicDensity M p x)
    ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => div_nonneg (radialDensity_nonneg ht)
      (Real.rpow_nonneg (zero_le_one.trans (one_le_radiusLog hM ⟨Real.sqrt_nonneg _,
        Real.sqrt_le_one.mpr (Real.sqrt_le_one.mpr ht.2)⟩)) _)) cHi
  rw [intervalIntegral.integral_div] at cmp
  have hwin := div_lt_div_of_pos_right window hD
  change Real.exp (-(3/2:ℝ))/(32*D) < x^3/4 * ∫ t in (0:ℝ)..1, cubicDensity M p x t
  calc
    _ = (Real.exp (-(3/2:ℝ))/32)/D := by ring
    _ < _ := hwin
    _ = x^3/4*((∫ t in a..b,density t)/D) := by norm_num [a,b,density]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (cmp.trans extend) (by positivity)

end Holland.Estimates
