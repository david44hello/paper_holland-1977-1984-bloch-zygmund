-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Holland.Estimates.LogMoment
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Tactic

/-! # The lower bound on the radial coefficient weight in (15) -/

@[expose] public noncomputable section
namespace Holland.Estimates
open MeasureTheory Set

def radialDensity (x q t : ℝ) :=
  t^(q*(x-1)/2)*(1-t)^(q-2)*Real.log (1/t)

def radialMoment (x q : ℝ) := x^q/4 * ∫ t in (0:ℝ)..1, radialDensity x q t

theorem radialDensity_integrable {x q : ℝ} (hx : 1 ≤ x) (hq : 3 ≤ q) :
    IntervalIntegrable (radialDensity x q) volume 0 1 := by
  have he : 0 ≤ q*(x-1)/2 := by positivity [sub_nonneg.mpr hx,show 0 ≤ q by linarith]
  have hlog : IntervalIntegrable (fun t : ℝ => Real.log (1/t)) volume 0 1 := by
    have eq : (fun t : ℝ => Real.log (1/t)) = -Real.log := by
      funext t
      simp [one_div, Pi.neg_apply]
    rw [eq]
    exact (intervalIntegral.intervalIntegrable_log' (a := 0) (b := 1)).neg
  exact hlog.continuousOn_mul (((Real.continuous_rpow_const he).mul
    ((Real.continuous_rpow_const (by linarith : 0 ≤ q-2)).comp (continuous_const.sub continuous_id))).continuousOn)

theorem radialDensity_nonneg {x q t : ℝ} (ht : t ∈ Ioc 0 1) : 0 ≤ radialDensity x q t :=
  mul_nonneg (mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr ht.2) _))
    (Real.log_nonneg ((le_div_iff₀ ht.1).mpr (by linarith [ht.2])))

/-- Uniform strict inequality at the left edge of the integration interval.
For x=1 the exponent vanishes. -/
theorem leftPower_gt {x q : ℝ} (hx : 1 ≤ x) (hq : 0 < q) :
    Real.exp (-q/2) < (1-1/x)^(q*(x-1)/2) := by
  rcases hx.eq_or_lt with hz | hx
  · subst x
    simpa using (Real.exp_lt_one_iff.mpr (by linarith : -q/2 < 0))
  have hx0 : 0 < x := by linarith
  have h₀ : 0 < 1-1/x := sub_pos.mpr ((div_lt_one hx0).mpr hx)
  have h₁ : 1-1/x < 1 := by linarith [one_div_pos.mpr hx0]
  have hh := Real.log_lt_sub_one_of_pos (inv_pos.mpr h₀)
    (by intro h; have := congrArg Inv.inv h; simp at this; linarith : (1-1/x)⁻¹ ≠ 1)
  rw [Real.log_inv] at hh
  have hmul := mul_lt_mul_of_pos_right hh (sub_pos.mpr hx)
  have cancel : ((1-1/x)⁻¹-1)*(x-1) = 1 := by field_simp; ring
  rw [cancel] at hmul
  rw [Real.rpow_def_of_pos h₀,Real.exp_lt_exp]
  nlinarith only [mul_lt_mul_of_pos_right hmul hq]

private theorem floor_eval {x q : ℝ} (hx : 0 < x) (hq : 0 < q) :
    x^q/4 * (1/(2*x) * (Real.exp (-q/2) * (1/(2*x))^(q-2) * (1/(2*x)))) =
      1/(4*(2*Real.sqrt (Real.exp 1))^q) := by
  let d := 1/(2*x)
  have hd : 0 < d := by dsimp [d]; positivity
  have hp : d*(d^(q-2)*d)=d^q := by
    have he := Real.rpow_add hd (q-2) 2
    rw [show q-2+2=q by ring,Real.rpow_two] at he
    rw [he]
    ring
  have hxq : x^q*d^q=(1/2:ℝ)^q := by
    rw [← Real.mul_rpow hx.le hd.le, show x*d=1/2 by dsimp [d]; field_simp]
  have hex : (Real.sqrt (Real.exp 1))^q = Real.exp (q/2) := by
    rw [← Real.exp_half, ← Real.exp_mul]; congr 1; ring
  have htwo : (1/2:ℝ)^q = ((2:ℝ)^q)⁻¹ := by rw [one_div,Real.inv_rpow (by norm_num)]
  change x^q/4 * (d * (Real.exp (-q/2) * d^(q-2) * d)) = _
  calc
    _ = ((x^q*d^q)/4)*Real.exp (-q/2) := by rw [← hp]; ring
    _ = _ := by
      rw [hxq,htwo,Real.mul_rpow (by norm_num) (Real.sqrt_nonneg _),hex,
        show -q/2=-(q/2) by ring,Real.exp_neg]
      ring

theorem radial_window_gt {x q : ℝ} (hx : 1 ≤ x) (hq : 3 ≤ q) :
    1/(4*(2*Real.sqrt (Real.exp 1))^q) <
      x^q/4 * ∫ t in (1-1/x)..(1-1/(2*x)), radialDensity x q t := by
  let d := 1/(2*x)
  let a := 1-1/x
  let b := 1-d
  let E := q*(x-1)/2
  have hx0 : 0 < x := by linarith
  have hq0 : 0 < q := by linarith
  have hd : 0 < d := by dsimp [d]; positivity
  have hrel : 1/x = 2*d := by dsimp [d]; field_simp
  have hA : 0 ≤ a := sub_nonneg.mpr ((div_le_one hx0).mpr hx)
  have hB : b ≤ 1 := by dsimp [b]; linarith
  have width : b-a=d := by dsimp [a,b]; rw [hrel]; ring
  have hab : a ≤ b := by linarith
  have he : 0 ≤ E := div_nonneg (mul_nonneg hq0.le (sub_nonneg.mpr hx)) (by norm_num)
  have hlow (t : ℝ) (ht : t ∈ Ioo a b) : a^E*d^(q-2)*d ≤ radialDensity x q t := by
    have ht0 : 0 < t := hA.trans_lt ht.1
    have hd' : d ≤ 1-t := by dsimp [b] at ht; linarith [ht.2]
    have hlog := Real.log_le_sub_one_of_pos ht0
    have hlog' : d ≤ Real.log (1/t) := by rw [one_div,Real.log_inv]; linarith
    apply mul_le_mul _ hlog' hd.le
      (mul_nonneg (Real.rpow_nonneg ht0.le _) (Real.rpow_nonneg (hd.le.trans hd') _))
    exact mul_le_mul (Real.rpow_le_rpow hA ht.1.le he) (Real.rpow_le_rpow hd.le hd' (by linarith))
      (Real.rpow_nonneg hd.le _) (Real.rpow_nonneg ht0.le _)
  have hi := radialDensity_integrable hx hq
  have hsubi := hi.mono_set (by rw [uIcc_of_le hab,uIcc_of_le zero_le_one]; exact Icc_subset_Icc hA hB)
  have low := intervalIntegral.integral_mono_on_of_le_Ioo hab intervalIntegrable_const hsubi hlow
  rw [intervalIntegral.integral_const,smul_eq_mul,width] at low
  have strict := leftPower_gt hx hq0
  change Real.exp (-q/2) < a^E at strict
  rw [← floor_eval hx0 hq0]
  apply mul_lt_mul_of_pos_left _ (by positivity)
  change d*(Real.exp (-q/2)*d^(q-2)*d) < _
  exact (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_right strict (Real.rpow_pos_of_pos hd _)) hd) hd).trans_le low

theorem radialMoment_gt {x q : ℝ} (hx : 1 ≤ x) (hq : 3 ≤ q) :
    1/(4*(2*Real.sqrt (Real.exp 1))^q) < radialMoment x q := by
  have hx0 : 0 < x := by linarith
  have ha : 0 ≤ 1-1/x := sub_nonneg.mpr ((div_le_one hx0).mpr hx)
  have hab : 1-1/x ≤ 1-1/(2*x) := by
    have h := one_div_le_one_div_of_le hx0 (by linarith : x ≤ 2*x)
    linarith
  have hb : 1-1/(2*x) ≤ 1 := by linarith [one_div_pos.mpr (by positivity : 0 < 2*x)]
  exact (radial_window_gt hx hq).trans_le (mul_le_mul_of_nonneg_left
    (intervalIntegral.integral_mono_interval (μ := volume) ha hab hb
      ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => radialDensity_nonneg (x := x) (q := q) ht)
      (radialDensity_integrable hx hq)) (by positivity))

end Holland.Estimates
