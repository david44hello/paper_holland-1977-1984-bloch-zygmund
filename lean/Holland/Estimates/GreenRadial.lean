-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-! # Integrating the differential equation for the circle mean against the Green kernel -/

@[expose] public noncomputable section
namespace Holland.Estimates
open MeasureTheory Set Filter
open scoped Topology

/-- The factor r makes the logarithmic kernel continuous at the center. -/
theorem greenWeight_cont {R : ℝ} (hR : 0 < R) :
    Continuous (fun r : ℝ => Real.log (R/r) * r) := by
  have eq : (fun r : ℝ => Real.log (R/r)*r) = fun r => Real.log R * r - r*Real.log r := by
    funext r
    by_cases hr : r=0
    · simp [hr]
    · rw [Real.log_div hR.ne' hr]; ring
  rw [eq]
  exact (continuous_const.mul continuous_id).sub Real.continuous_mul_log

/-- If (r*M'(r))' = r*K(r), integrating the Green weight gives M(R)-M(0).
All hypotheses live on the closed disk radius under consideration. -/
theorem green_radial {M v K : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hM : ContinuousOn M (Icc 0 R)) (hv : ContinuousOn v (Icc 0 R))
    (hK : ContinuousOn K (Icc 0 R)) (dM : ∀ r ∈ Ioo 0 R, HasDerivAt M (v r) r)
    (dflux : ∀ r ∈ Ioo 0 R, HasDerivAt (fun t => t*v t) (r*K r) r) :
    ∫ r in (0:ℝ)..R, K r * (Real.log (R/r)*r) = M R - M 0 := by
  let P (t : ℝ) := M t + v t*(Real.log (R/t)*t)
  have pc : ContinuousOn P (Icc 0 R) := hM.add (hv.mul (greenWeight_cont hR).continuousOn)
  have hd (r : ℝ) (hr : r ∈ Ioo 0 R) : HasDerivAt P (K r*(Real.log (R/r)*r)) r := by
    have logder := ((Real.hasDerivAt_log hr.1.ne').const_sub (Real.log R))
    have he : (fun t : ℝ => Real.log (R/t)) =ᶠ[nhds r] (fun t => Real.log R-Real.log t) := by
      filter_upwards [eventually_ne_nhds hr.1.ne'] with t ht using Real.log_div hR.ne' ht
    have hlog := logder.congr_of_eventuallyEq he
    have hh := (dM r hr).add ((dflux r hr).mul hlog)
    have eq : P = fun t => M t+(t*v t)*Real.log (R/t) := by funext t; dsimp [P]; ring
    rw [eq]
    convert hh using 1 <;> field_simp [hr.1.ne'] <;> ring
  have hi : IntervalIntegrable (fun r => K r * (Real.log (R/r)*r)) volume 0 R := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hR.le]
    exact hK.mul (greenWeight_cont hR).continuousOn
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR.le pc hd hi]
  simp [P, hR.ne']

end Holland.Estimates
