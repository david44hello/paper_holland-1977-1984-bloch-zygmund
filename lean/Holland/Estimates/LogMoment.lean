-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Holland.Estimates.Quartic
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-! # Logarithmic radial moments and the exact quartic weight -/

@[expose] public noncomputable section
namespace Holland.Estimates
open MeasureTheory Set

private def logPrimitive (b x : ℝ) := (x^b - x^b*Real.log (x^b))/b^2

private theorem prim_cont {b : ℝ} (hb : 0 < b) : Continuous (logPrimitive b) := by
  have h := Real.continuous_rpow_const hb.le
  exact (h.sub (Real.continuous_mul_log.comp h)).div_const _

private theorem prim_deriv {b x : ℝ} (hb : 0 < b) (hx : 0 < x) :
    HasDerivAt (logPrimitive b) (x^(b-1)*Real.log (1/x)) x := by
  have h := (Real.hasDerivAt_rpow_const (x := x) (p := b) (Or.inl hx.ne'))
  have hlog := (Real.hasDerivAt_mul_log (Real.rpow_pos_of_pos hx b).ne').comp x h
  convert (h.sub hlog).div_const (b^2) using 1
  · rfl
  · rw [one_div,Real.log_inv,Real.log_rpow hx]
    field_simp
    ring

theorem log_moment {m : ℝ} (hm : -1 < m) :
    IntervalIntegrable (fun t : ℝ => t^m * Real.log (1/t)) volume 0 1 ∧
    (∫ t : ℝ in 0..1, t^m * Real.log (1/t)) = 1/(m+1)^2 := by
  let b := m+1
  have hb : 0 < b := by dsimp [b]; linarith
  have hd (t : ℝ) (ht : t ∈ Ioo 0 1) :
      HasDerivAt (logPrimitive b) (t^m*Real.log (1/t)) t := by
    simpa [b] using prim_deriv hb ht.1
  have hint : IntervalIntegrable (fun t : ℝ => t^m * Real.log (1/t)) volume 0 1 := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
    apply intervalIntegral.integrableOn_deriv_of_nonneg (prim_cont hb).continuousOn hd
    intro t ht
    apply mul_nonneg (Real.rpow_nonneg ht.1.le _)
    exact Real.log_nonneg ((le_div_iff₀ ht.1).mpr (by linarith [ht.2]))
  refine ⟨hint,?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one (prim_cont hb).continuousOn hd hint]
  simp [logPrimitive,b,Real.zero_rpow hb.ne']

/-- The substituted radial weight in (15) at q=4, with frequency n+1. -/
theorem quartic_integral (n : ℕ) :
    ((n:ℝ)+1)^4/4 * (∫ t : ℝ in 0..1, t^(2*n) * (1-t)^2 * Real.log (1/t)) =
      quarticMoment ((n:ℝ)+1) := by
  let f (k : ℕ) (t : ℝ) := t^k*Real.log (1/t)
  have h (k : ℕ) : IntervalIntegrable (f k) volume 0 1 ∧
      (∫ t in (0:ℝ)..1, f k t) = 1/((k:ℝ)+1)^2 := by
    simpa [f] using log_moment (m := (k:ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have eq : (fun t : ℝ => t^(2*n)*(1-t)^2*Real.log (1/t)) =
      fun t => f (2*n) t - 2*f (2*n+1) t + f (2*n+2) t := by
    funext t
    simp only [f,pow_succ]
    ring
  rw [eq,intervalIntegral.integral_add ((h _).1.sub ((h _).1.const_mul 2)) (h _).1,
    intervalIntegral.integral_sub (h _).1 ((h _).1.const_mul 2),intervalIntegral.integral_const_mul,
    (h _).2,(h _).2,(h _).2]
  unfold quarticMoment
  push_cast
  ring_nf

end Holland.Estimates
