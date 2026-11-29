-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Holland.Defs.Basic
public import Mathlib.Analysis.Complex.Poisson
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic

/-! # The angular Poisson kernel in the necessity argument of §2.1(a)

Angles are in radians. All interval integrals below use ordinary Lebesgue
measure. The circle convolution carries its own factor `1 / (2 * π)`.
-/

@[expose] public noncomputable section

namespace Holland.Counterexample.PoissonNecessity

open MeasureTheory Filter Set Real Metric
open scoped Topology

def den (r t : ℝ) := (1-r)^2 + 4*r * sin (t/2)^2
def kernel (r t : ℝ) := (1-r^2) / den r t
def first (r t : ℝ) := (-(1-r^2)*2*r) * sin t / den r t ^ 2
def second (r t : ℝ) := (1-r^2) * (-(2*r) * cos t / den r t ^ 2 +
  8*r^2 * sin t ^ 2 / den r t ^ 3)

theorem den_eq (r t : ℝ) : den r t = 1 + r^2 - 2*r*cos t := by
  have h : cos t = 1 - 2 * sin (t/2)^2 := by
    simpa only [show 2*(t/2) = t by ring] using Real.cos_two_mul_eq_one_sub (t/2)
  rw [den, h]
  ring

theorem den_pos {r : ℝ} (hr : r ∈ Ico 0 1) (t : ℝ) : 0 < den r t :=
  add_pos_of_pos_of_nonneg (sq_pos_of_pos (sub_pos.mpr hr.2))
    (mul_nonneg (mul_nonneg (by norm_num) hr.1) (sq_nonneg _))

theorem den_hasDerivAt (r t : ℝ) : HasDerivAt (den r) (2*r*sin t) t := by
  rw [funext (den_eq r)]
  convert (hasDerivAt_const t (1+r^2)).sub ((Real.hasDerivAt_cos t).const_mul (2*r)) using 1
  <;> ring

theorem kernel_hasDerivAt {r : ℝ} (hr : r ∈ Ico 0 1) (t : ℝ) :
    HasDerivAt (kernel r) (first r t) t := by
  convert (hasDerivAt_const t (1-r^2)).div (den_hasDerivAt r t) (den_pos hr t).ne' using 1
  all_goals first | rfl | (funext x; rfl) | (dsimp only [first]; ring)

theorem first_hasDerivAt {r : ℝ} (hr : r ∈ Ico 0 1) (t : ℝ) :
    HasDerivAt (first r) (second r t) t := by
  have hp := den_pos hr t
  convert ((Real.hasDerivAt_sin t).const_mul (-(1-r^2)*2*r)).div
    ((den_hasDerivAt r t).pow 2) (pow_ne_zero 2 hp.ne') using 1
  all_goals first | rfl | (funext x; rfl) | (dsimp only [second, Pi.pow_apply]; field_simp [hp.ne'] <;> ring)

theorem deriv_kernel {r : ℝ} (hr : r ∈ Ico 0 1) : deriv (kernel r) = first r :=
  funext fun t ↦ (kernel_hasDerivAt hr t).deriv

theorem deriv_deriv_kernel {r : ℝ} (hr : r ∈ Ico 0 1) :
    deriv (deriv (kernel r)) = second r := by
  rw [deriv_kernel hr]
  exact funext fun t ↦ (first_hasDerivAt hr t).deriv

theorem continuous_second {r : ℝ} (hr : r ∈ Ico 0 1) : Continuous (second r) := by
  have hd : Continuous (den r) := continuous_iff_continuousAt.mpr fun t ↦ (den_hasDerivAt r t).continuousAt
  unfold second
  exact continuous_const.mul (((continuous_const.mul Real.continuous_cos).div (hd.pow 2)
    (fun t ↦ pow_ne_zero _ (den_pos hr t).ne')).add
    ((continuous_const.mul (Real.continuous_sin.pow 2)).div (hd.pow 3)
      (fun t ↦ pow_ne_zero _ (den_pos hr t).ne')))

theorem second_even (r t : ℝ) : second r (-t) = second r t := by
  simp only [second, den_eq, Real.cos_neg, Real.sin_neg, neg_sq]

theorem integral_second_zero {r : ℝ} (hr : r ∈ Ico 0 1) :
    (∫ t in 0..π, second r t) = 0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ first_hasDerivAt hr t)
    ((continuous_second hr).intervalIntegrable _ _)]
  simp [first]

private theorem sin_sq_le_half (t : ℝ) : sin t ^ 2 ≤ 4 * sin (t/2)^2 := by
  have h : sin t = 2 * sin (t/2) * cos (t/2) := by
    simpa only [show 2*(t/2) = t by ring] using Real.sin_two_mul (t/2)
  calc
    _ = (4 * sin (t/2)^2) * cos (t/2)^2 := by rw [h]; ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) (by nlinarith [Real.sin_sq_add_cos_sq (t/2), sq_nonneg (sin (t/2))])

/-- The absolute pointwise bound in the paper, valid at every angle. -/
theorem abs_second_le {r : ℝ} (hr : r ∈ Ico 0 1) (t : ℝ) :
    |second r t| ≤ 20*r*(1-r) / den r t ^ 2 := by
  let D := den r t
  have hD : 0 < D := den_pos hr t
  have h₀ : 0 ≤ 1-r^2 := sub_nonneg.mpr (pow_le_one₀ hr.1 hr.2.le)
  have hsin : r * sin t ^ 2 ≤ D := by
    have h := mul_le_mul_of_nonneg_left (sin_sq_le_half t) hr.1
    dsimp [D, den]
    nlinarith [sq_nonneg (1-r)]
  have hA : |-(2*r) * cos t / D^2| ≤ (2*r) / D^2 := by
    rw [abs_div, abs_mul, abs_neg, abs_of_nonneg (mul_nonneg (by norm_num) hr.1),
      abs_of_nonneg (sq_nonneg D)]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (by positivity [hr.1]) (Real.abs_cos_le_one t)) (sq_nonneg D)
  have hB : |8*r^2 * sin t^2 / D^3| ≤ (8*r) / D^2 := by
    rw [abs_of_nonneg (by positivity), div_le_iff₀ (pow_pos hD _)]
    calc
      _ ≤ (8*r) * D := by nlinarith [mul_le_mul_of_nonneg_left hsin (show 0 ≤ 8*r by positivity [hr.1])]
      _ = _ := by field_simp [hD.ne']
  change |(1-r^2) * (_ + _)| ≤ 20*r*(1-r) / D^2
  rw [abs_mul, abs_of_nonneg h₀]
  calc
    _ ≤ (1-r^2) * ((2*r)/D^2 + (8*r)/D^2) :=
      mul_le_mul_of_nonneg_left ((abs_add_le ..).trans (add_le_add hA hB)) h₀
    _ = (10*r*(1-r^2)) / D^2 := by ring
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      nlinarith [mul_nonneg hr.1 (sq_nonneg (1-r))]

theorem den_quadratic_lower {r t : ℝ} (hr : 0 ≤ r) (ht : t ∈ Icc 0 π) :
    (1-r)^2 + (4*r/π^2)*t^2 ≤ den r t := by
  have hs : t/π ≤ sin (t/2) := by
    convert Real.mul_le_sin (x := t/2) (by linarith [ht.1]) (by linarith [ht.2]) using 1 <;> ring
  have hp := pow_le_pow_left₀ (div_nonneg ht.1 Real.pi_pos.le) hs 2
  unfold den
  apply add_le_add le_rfl
  calc
    _ = (4*r)*(t/π)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hp (by positivity)

private theorem rational_primitive {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ -(1/(2*b)) / (a+b*x^2)) (t / (a+b*t^2)^2) t := by
  have hD : 0 < a + b*t^2 := by positivity
  have h := (hasDerivAt_const t a).add (((hasDerivAt_id t).pow 2).const_mul b)
  convert (hasDerivAt_const t (-(1/(2*b)))).div h hD.ne' using 1
  all_goals first | rfl | (funext x; rfl) | (dsimp; field_simp [hb.ne', hD.ne'] <;> ring)

theorem integral_quadratic_majorant {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (R : ℝ) :
    (∫ t in 0..R, t / (a+b*t^2)^2) = 1/(2*b*a) - 1/(2*b*(a+b*R^2)) := by
  have hc : Continuous (fun t : ℝ ↦ t / (a+b*t^2)^2) :=
    continuous_id.div ((continuous_const.add (continuous_const.mul (continuous_id.pow 2))).pow 2)
      (fun t ↦ pow_ne_zero _ (by positivity : 0 < a+b*t^2).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ rational_primitive ha hb t) (hc.intervalIntegrable _ _)]
  simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero, neg_div, div_div]
  abel

theorem integral_Ioi_quadratic_majorant {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ t in Ioi (0 : ℝ), t / (a+b*t^2)^2) = 1/(2*b*a) := by
  have ht : Tendsto (fun x : ℝ ↦ a+b*x^2) atTop atTop :=
    tendsto_atTop_add_const_left atTop a ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).const_mul_atTop hb)
  have hz : Tendsto (fun x : ℝ ↦ -(1/(2*b)) / (a+b*x^2)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, div_eq_mul_inv, mul_zero] using
      (tendsto_inv_atTop_zero.comp ht).const_mul (-(1/(2*b)))
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun x _ ↦ rational_primitive ha hb x)
    (fun x hx ↦ div_nonneg hx.le (sq_nonneg _)) hz]
  simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero, zero_sub, neg_div, neg_neg, div_div]

/-- The weighted curvature estimate with the exact printed constant. -/
theorem integral_weighted_abs_second_le {r : ℝ} (hr : r ∈ Ico 0 1) :
    (∫ t in 0..π, t * |second r t|) ≤ 5*π^2 / (2*(1-r)) := by
  rcases hr.1.eq_or_lt with h | h
  · subst r
    simp [second] <;> positivity
  let a := (1-r)^2
  let b := 4*r/π^2
  let C := 20*r*(1-r)
  have ha : 0 < a := sq_pos_of_pos (sub_pos.mpr hr.2)
  have hb : 0 < b := by dsimp [b]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity [sub_pos.mpr hr.2]
  have hm : Continuous (fun t : ℝ ↦ C * (t/(a+b*t^2)^2)) :=
    continuous_const.mul (continuous_id.div ((continuous_const.add (continuous_const.mul (continuous_id.pow 2))).pow 2)
      (fun t ↦ pow_ne_zero _ (by positivity : 0 < a+b*t^2).ne'))
  calc
    _ ≤ ∫ t in 0..π, C * (t/(a+b*t^2)^2) := by
      apply intervalIntegral.integral_mono_on Real.pi_pos.le
        ((continuous_id.mul (continuous_second hr).abs).intervalIntegrable ..) (hm.intervalIntegrable ..)
      intro t ht
      have hlow : a+b*t^2 ≤ den r t := den_quadratic_lower hr.1 ht
      calc
        _ ≤ t * (C / den r t ^ 2) := mul_le_mul_of_nonneg_left (abs_second_le hr t) ht.1
        _ ≤ t * (C / (a+b*t^2)^2) := mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left hC (by positivity) (pow_le_pow_left₀ (by positivity) hlow 2)) ht.1
        _ = _ := by ring
    _ = C * (1/(2*b*a) - 1/(2*b*(a+b*π^2))) := by
      rw [intervalIntegral.integral_const_mul, integral_quadratic_majorant ha hb]
    _ ≤ C * (1/(2*b*a)) := mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) hC
    _ = _ := by dsimp [C, a, b]; field_simp [Real.pi_ne_zero, h.ne', (sub_pos.mpr hr.2).ne']; ring

end Holland.Counterexample.PoissonNecessity
