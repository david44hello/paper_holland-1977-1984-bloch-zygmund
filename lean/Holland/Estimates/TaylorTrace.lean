-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Holland.Counterexample.HardyTwo
public import Holland.Counterexample.TaylorDerivative
public import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic

/-! # Taylor coefficients of the radial derivative of an arbitrary disk series -/

@[expose] public noncomputable section
namespace Holland.Estimates
open MeasureTheory Set Filter
open scoped Topology Classical

theorem taylor_derivative_coeffs {F : ℂ → ℂ} {a : ℕ → ℂ} (h : HasTaylorCoefficients F a) :
    HasTaylorCoefficients (deriv F) (fun n => a (n+1)*((n:ℂ)+1)) := by
  intro z hz
  have hz1 : ‖z‖ < 1 := by simpa [disc] using hz
  let ρ := (‖z‖+1)/2
  let R := (ρ+1)/2
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hzρ : ‖z‖ < ρ := by dsimp [ρ]; linarith
  have hρ1 : ρ < 1 := by dsimp [ρ]; linarith
  have hρR : ρ < R := by dsimp [R]; linarith
  have hR : 0 < R := hρ.trans hρR
  have hR1 : R < 1 := by dsimp [R]; linarith
  have hRmem : (R:ℂ) ∈ disc := by simpa [disc,Real.norm_eq_abs,abs_of_pos hR] using hR1
  obtain ⟨B,hB⟩ := (h R hRmem).summable.tendsto_atTop_zero.norm.bddAbove_range
  have hcoef (n : ℕ) : ‖a n‖*R^n ≤ B := by
    simpa [norm_mul,norm_pow,Real.norm_eq_abs,abs_of_pos hR] using hB (Set.mem_range_self n)
  let u (n : ℕ) := (B/ρ)*((n:ℝ)*(ρ/R)^n)
  have hu : Summable u := by
    have hh : ‖ρ/R‖ < 1 := by rw [Real.norm_of_nonneg (div_nonneg hρ.le hR.le), div_lt_one hR]; exact hρR
    simpa [u,pow_one] using (summable_pow_mul_geometric_of_norm_lt_one 1 hh).mul_left (B/ρ)
  let term (n : ℕ) (y : ℂ) := a n*((n:ℂ)*y^(n-1))
  have dom (n : ℕ) (y : ℂ) (hy : y ∈ Metric.ball (0:ℂ) ρ) : ‖term n y‖ ≤ u n := by
    have hyy : ‖y‖ ≤ ρ := (show ‖y‖ < ρ by simpa using hy).le
    cases n with
    | zero => simp [term,u]
    | succ n =>
      simp only [term,norm_mul,norm_pow,Complex.norm_natCast,Nat.succ_sub_one]
      calc
        _ ≤ ‖a (n+1)‖ * ((n+1:ℕ)*ρ^n) := by gcongr
        _ = (‖a (n+1)‖*R^(n+1))*(((n+1:ℕ):ℝ)/ρ*(ρ/R)^(n+1)) := by
          rw [div_pow ρ R (n+1),pow_succ ρ n,pow_succ R n]
          field_simp <;> ring
        _ ≤ B*(((n+1:ℕ):ℝ)/ρ*(ρ/R)^(n+1)) := mul_le_mul_of_nonneg_right (hcoef _) (by positivity)
        _ = _ := by dsimp [u]; ring
  have hzB : z ∈ Metric.ball (0:ℂ) ρ := by simpa using hzρ
  have hd := hasDerivAt_tsum_of_isPreconnected (g := fun n (y:ℂ) => a n*y^n)
    (g' := term) hu Metric.isOpen_ball (convex_ball (0:ℂ) ρ).isPreconnected
    (fun n y _ => (hasDerivAt_pow n y).const_mul (a n)) dom hzB (h z hz).summable hzB
  have hdF : HasDerivAt F (∑' n, term n z) z := hd.congr_of_eventuallyEq (by
    filter_upwards [Metric.isOpen_ball.mem_nhds hzB] with y hy
    exact (h y (Metric.ball_subset_ball hρ1.le hy)).tsum_eq.symm)
  rw [hdF.deriv]
  have hsum := (hu.of_norm_bounded (fun n => dom n z hzB)).hasSum
  have htail := (hasSum_nat_add_iff' 1).mpr hsum
  simpa [term, Nat.succ_sub_one, mul_assoc] using htail

theorem radial_mem {r : ℝ} (hr : r ∈ Ico 0 1) (x : Torus) : (r:ℂ)*fourier 1 x ∈ disc := by
  simpa [disc, norm_mul, (show ‖fourier 1 x‖=1 from Circle.norm_coe _),
    Real.norm_eq_abs, abs_of_nonneg hr.1] using hr.2

def derivativeTrace {F : ℂ → ℂ} (hf : DifferentiableOn ℂ F disc) {r : ℝ} (hr : r ∈ Ico 0 1) :
    C(Torus,ℂ) :=
  ⟨fun x => deriv F ((r:ℂ)*fourier 1 x), (hf.analyticOnNhd Metric.isOpen_ball).deriv.continuousOn.comp_continuous
    (continuous_const.mul (fourier 1).continuous) (radial_mem hr)⟩

theorem trace_coeff {F : ℂ → ℂ} {a : ℕ → ℂ} (hf : DifferentiableOn ℂ F disc)
    (h : HasTaylorCoefficients F a) {r : ℝ} (hr : r ∈ Ico 0 1) (n : ℕ) :
    fourierCoeff (T := (1:ℝ)) (derivativeTrace hf hr) (n:ℤ) = a (n+1)*((n:ℂ)+1)*(r:ℂ)^n :=
  Holland.Counterexample.fourierCoeff_radialTrace_nat (taylor_derivative_coeffs h) hr n

theorem realpart_mean {F : ℂ → ℂ} {a : ℕ → ℂ} (hf : DifferentiableOn ℂ F disc)
    (h : HasTaylorCoefficients F a) {r : ℝ} (hr : r ∈ Ico 0 1) :
    (∫ x : Torus, (F ((r:ℂ)*fourier 1 x)).re ∂haar) = (F 0).re := by
  letI : IsProbabilityMeasure haar := by unfold haar; infer_instance
  have hc : Continuous (fun x : Torus => F ((r:ℂ)*fourier 1 x)) :=
    hf.continuousOn.comp_continuous (continuous_const.mul (fourier 1).continuous) (radial_mem hr)
  have ha : a 0 = F 0 := by
    have hs := (h 0 (by simp [disc])).tsum_eq
    rw [tsum_eq_single 0 (fun n hn => by simp [zero_pow hn])] at hs
    simpa using hs
  have hcoef := Holland.Counterexample.fourierCoeff_radialTrace_nat h hr 0
  have hh : (∫ x : Torus, F ((r:ℂ)*fourier 1 x) ∂haar) = F 0 := by
    simpa [fourierCoeff,haar,ha] using hcoef
  exact (integral_re (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).trans
    (congrArg Complex.re hh)

end Holland.Estimates
