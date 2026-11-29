-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Holland.Supplement.PrimitivePotential
public import Holland.Counterexample.SignedDifference
public import Holland.Estimates.RadialMoment
public import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Tactic

/-! # Joining the Poisson second difference to the Schwarz radial derivative -/

@[expose] public noncomputable section

namespace Holland.Supplement.PrimitivePotential

open MeasureTheory Set Filter Complex Metric Holland.Counterexample Holland.Counterexample.SignedDyadic
open scoped Topology Real

theorem differentiable_H (s : Signed) (hs : Atomless s) : DifferentiableOn ℂ (H s) disc := by
  let B := (pos s).real univ + (neg s).real univ
  have hc (n : ℕ) : ‖coeffH s n‖ ≤ B/π := by
    have hm (ν : Measure Torus) [IsFiniteMeasure ν] : ‖fsCoeff ν n‖ ≤ ν.real univ := by
      simpa [fsCoeff] using (norm_integral_le_of_norm_le_const (μ := ν) (C := (1:ℝ))
        (f := fun t : Torus => fourier (-(n:ℤ)) t) (Eventually.of_forall fun t => (Circle.norm_coe _).le))
    have hnum := (norm_sub_le (fsCoeff (pos s) n) (fsCoeff (neg s) n)).trans (add_le_add (hm _) (hm _))
    rcases n with _ | j
    · simp only [coeffH,Nat.cast_zero,mul_zero,div_zero,norm_zero]
      exact div_nonneg (add_nonneg measureReal_nonneg measureReal_nonneg) Real.pi_pos.le
    · rw [coeffH,norm_div,norm_mul,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
      apply div_le_div₀ (show 0 ≤ B from add_nonneg measureReal_nonneg measureReal_nonneg) hnum Real.pi_pos
      exact le_mul_of_one_le_right Real.pi_pos.le (by exact_mod_cast Nat.succ_pos j)
  intro z hz
  exact (taylor_hasDerivAt (H_series s hs) hc hz).differentiableAt.differentiableWithinAt

private theorem euler_diff {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f disc) :
    DifferentiableOn ℂ (euler f) disc :=
  differentiableOn_id.mul (hf.analyticOnNhd Metric.isOpen_ball).deriv.differentiableOn

private theorem wave_mem {r : ℝ} (hr : r ∈ Ico 0 1) (θ : ℝ) : (r:ℂ)*wave θ ∈ disc := by
  simpa [wave,disc,norm_mul,Real.norm_eq_abs,abs_of_nonneg hr.1] using hr.2

private theorem angular_deriv {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f disc) {r : ℝ}
    (hr : r ∈ Ico 0 1) (θ : ℝ) :
    HasDerivAt (fun t : ℝ => f ((r:ℂ)*wave t)) (I*euler f ((r:ℂ)*wave θ)) θ := by
  have hw : HasDerivAt (fun t : ℝ => (r:ℂ)*wave t) (((r:ℂ)*wave θ)*I) θ := by
    have he : (fun t : ℝ => (r:ℂ)*wave t) = circleMap 0 r := by funext t; simp [circleMap,wave]
    rw [he]
    simpa [circleMap,wave] using hasDerivAt_circleMap 0 r θ
  have hz := wave_mem hr θ
  have h := ((hf _ hz).differentiableAt (Metric.isOpen_ball.mem_nhds hz)).hasDerivAt.scomp θ hw
  convert h using 1
  · rfl
  · simp only [euler,smul_eq_mul]; ring

theorem imag_Φ_eq (s : Signed) (hs : Atomless s) {r : ℝ} (hr : r ∈ Ico 0 1) (θ : ℝ) :
    -(Φ s ((r:ℂ)*wave θ)).im = deriv (deriv
      (PoissonConvolution.mean (PoissonNecessity.kernel r) (fun a => U s (phase a)))) θ := by
  let f := H s
  have hF := differentiable_H s hs
  have h₁ (t : ℝ) : HasDerivAt (fun y : ℝ => (f ((r:ℂ)*wave y)).im) (euler f ((r:ℂ)*wave t)).re t := by
    simpa only [Function.comp_def,Complex.imCLM_apply,Complex.I_mul_im] using
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (angular_deriv hF hr t)
  have h₂ := Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ (angular_deriv (euler_diff hF) hr θ)
  rw [← show (fun y : ℝ => (f ((r:ℂ)*wave y)).im) = _ from funext (imag_H s hs hr)]
  rw [show deriv (fun y : ℝ => (f ((r:ℂ)*wave y)).im) = fun y => (euler f ((r:ℂ)*wave y)).re from
    funext fun t => (h₁ t).deriv]
  simpa only [f,Φ,Function.comp_def,Complex.reCLM_apply,Complex.I_mul_re] using h₂.deriv.symm

private theorem phase_periodic : Function.Periodic phase (2*π) := by
  intro t
  rw [phase_add]
  have he : phase (2*π) = 0 := by
    simp only [phase,div_self (by positivity : 2*π ≠ 0)]
    exact AddCircle.coe_period (1:ℝ)
  rw [he,add_zero]

theorem imag_bound (s : Signed) (hs : Atomless s) {A : ℝ} (hA : 0 ≤ A)
    (hz : ∀ θ h : ℝ, 0 < h → |Holland.secondDifference (radianPrimitive s) θ h| ≤ A*h)
    {r : ℝ} (hr : r ∈ Ico 0 1) (θ : ℝ) :
    |(Φ s ((r:ℂ)*wave θ)).im| ≤ (5*π/4)*A/(1-r) := by
  let u := fun t => U s (phase t)
  have hcont : Continuous u := ((continuous_W s hs).sub continuous_const).comp
    ((AddCircle.continuous_mk' 1).comp (continuous_id.div_const _))
  have hper : Function.Periodic u (2*π) := fun t => congrArg (U s) (phase_periodic t)
  have hu (x h : ℝ) : Holland.secondDifference u x h = Holland.secondDifference (radianPrimitive s) x h := by
    simp only [u,U,Holland.secondDifference,primitive_eq]; ring
  have h := PoissonConvolution.curvature_bound hr hcont hper hA (fun x t ht => by rw [hu]; exact hz x t ht) θ
  rw [← imag_Φ_eq s hs hr θ,abs_neg] at h
  exact h

theorem derivative_bound (s : Signed) (hs : Atomless s) {A : ℝ} (hA : 0 ≤ A)
    (hz : ∀ θ h : ℝ, 0 < h → |Holland.secondDifference (radianPrimitive s) θ h| ≤ A*h)
    {ρ : ℝ} (hρ : ρ ∈ Ico 0 1) : ‖deriv (Φ s) (ρ:ℂ)‖ ≤ 10*π*A/(1-ρ)^2 := by
  apply SchwarzStep.midpoint_estimate (Φ := Φ s) hρ hA (euler_diff (euler_diff (differentiable_H s hs)))
  intro ζ hζ
  have hnorm : ‖ζ‖ = (1+ρ)/2 := by simpa using hζ
  have hr : (1+ρ)/2 ∈ Ico (0:ℝ) 1 := ⟨by linarith [hρ.1],by linarith [hρ.2]⟩
  have hw : (((1+ρ)/2:ℝ):ℂ)*wave ζ.arg = ζ := by rw [← hnorm]; exact Complex.norm_mul_exp_arg_mul_I ζ
  simpa only [hw] using imag_bound s hs hA hz hr ζ.arg

theorem radial_bound (s : Signed) (hs : Atomless s) {A : ℝ} (hA : 0 ≤ A)
    (hz : ∀ θ h : ℝ, 0 < h → |Holland.secondDifference (radianPrimitive s) θ h| ≤ A*h)
    {r : ℝ} (hr : r ∈ Ico 0 1) : (Φ s (r:ℂ)).re ≤ 10*π*A/(1-r) := by
  let C := 10*π*A
  let f := fun t : ℝ => C/(1-t) - (Φ s (t:ℂ)).re
  have hdiff : DifferentiableOn ℂ (Φ s) disc := euler_diff (euler_diff (differentiable_H s hs))
  have hd (t : ℝ) (ht : t ∈ Icc 0 r) :
      HasDerivAt f (C/(1-t)^2 - (deriv (Φ s) (t:ℂ)).re) t := by
    have ht1 := ht.2.trans_lt hr.2
    have hm : (t:ℂ) ∈ disc := by simpa [disc,Real.norm_eq_abs,abs_of_nonneg ht.1] using ht1
    have hreal := ((hdiff _ hm).differentiableAt (Metric.isOpen_ball.mem_nhds hm)).hasDerivAt.real_of_complex
    have hi := (hasDerivAt_const t C).div ((hasDerivAt_id t).const_sub 1) (sub_pos.mpr ht1).ne'
    convert hi.sub hreal using 1
    · rfl
    · simp [id_eq]; try ring
  have hmono : MonotoneOn f (Icc 0 r) := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc ..)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt) (fun t ht => by
      have ht' := interior_subset ht
      exact sub_nonneg.mpr ((Complex.re_le_norm _).trans (derivative_bound s hs hA hz ⟨ht'.1, ht'.2.trans_lt hr.2⟩)))
  have hi := hmono (left_mem_Icc.mpr hr.1) (right_mem_Icc.mpr hr.1) hr.1
  simp only [f,Φ,euler,Complex.ofReal_zero,zero_mul,Complex.zero_re,sub_zero,div_one] at hi
  change C ≤ C/(1-r) - (Φ s (r:ℂ)).re at hi
  dsimp only [C] at hi
  linarith [mul_nonneg (by positivity : 0 ≤ 10*π) hA]

/-- The original sampling radius from the printed proof. -/
def radius (k : ℕ) : ℝ := 1-1/(2:ℝ)^(k+1)

private theorem radius_mem (k : ℕ) : radius k ∈ Ioo (0:ℝ) 1 := by
  have hp : 1 < (2:ℝ)^(k+1) := one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero _)
  exact ⟨sub_pos.mpr ((div_lt_one (by positivity)).mpr hp),sub_lt_self _ (by positivity)⟩

theorem sampled_power {k n : ℕ} (hn : n ∈ dyadicBlock k) :
    Real.exp (-1) < radius k ^ n := by
  let m := 2^(k+1) - 1
  have hpow : 1 ≤ (2:ℕ)^(k+1) := one_le_pow₀ (by decide)
  have hm : (m:ℝ) = (2:ℝ)^(k+1)-1 := by simp only [m,Nat.cast_sub hpow,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one]
  have hs := Estimates.leftPower_gt (x := (2:ℝ)^(k+1)) (q := 2) (one_le_pow₀ (by norm_num)) (by norm_num)
  rw [show -(2:ℝ)/2 = -1 by norm_num,
    show 2*((2:ℝ)^(k+1)-1)/2 = (m:ℝ) by rw [hm]; ring,Real.rpow_natCast] at hs
  have hn' : n ≤ m := by have := (Finset.mem_Ico.mp hn).2; unfold m; omega
  exact hs.trans_le (pow_le_pow_of_le_one (radius_mem k).1.le (radius_mem k).2.le hn')

theorem sampled_block (s : Signed) (hs : Atomless s) (hc : Nonnegative s) (k : ℕ) :
    ((2:ℝ)^k * Real.exp (-1) / π) * blocks s k ≤ (Φ s (radius k : ℂ)).re := by
  let r := radius k
  let a (n : ℕ) : ℝ := (n:ℝ)*(coeff s n).re/π*r^n
  have hr := radius_mem k
  have hreal := Complex.hasSum_re (Φ_series s hs (r:ℂ) (by simpa [disc,r,Real.norm_eq_abs,abs_of_pos hr.1] using hr.2))
  have ha : HasSum a (Φ s (r:ℂ)).re := by
    apply hreal.congr_fun
    intro n
    have coe_eq : ((a n : ℝ) : ℂ) = ((n:ℂ)*coeff s (n:ℤ)/(π:ℂ)) * (r:ℂ)^n := by
      simp only [a,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_pow,coeff_real s hc]
    exact congrArg Complex.re coe_eq
  rw [blocks,Finset.mul_sum]
  have hle := (ha.summable.sum_le_tsum (dyadicBlock k) (fun n _ => by dsimp [a,r]; positivity [(hc n).2,hr.1])).trans_eq ha.tsum_eq
  refine le_trans (Finset.sum_le_sum fun n hn => ?_) hle
  rw [coeff_norm s hc]
  have hlow : (2:ℝ)^k ≤ n := by exact_mod_cast (Finset.mem_Ico.mp hn).1
  have hb := mul_le_mul hlow (sampled_power hn).le (Real.exp_pos _).le (Nat.cast_nonneg (α := ℝ) n)
  have hmul := mul_le_mul_of_nonneg_right hb ((hc n).2)
  dsimp only [a,r]
  field_simp [Real.pi_pos]
  linarith only [hmul]

theorem printed_reverse_bound (s : Signed) (hs : Atomless s) (hc : Nonnegative s) {A : ℝ}
    (hA : 0 ≤ A) (hz : ∀ θ h : ℝ, 0 < h → |Holland.secondDifference (radianPrimitive s) θ h| ≤ A*h)
    (k : ℕ) : blocks s k ≤ 20*π^2*Real.exp 1*A := by
  have he := (sampled_block s hs hc k).trans (radial_bound s hs hA hz (show radius k ∈ Ico (0:ℝ) 1 from ⟨(radius_mem k).1.le,(radius_mem k).2⟩))
  rw [radius,sub_sub_cancel,div_div_eq_mul_div,div_one,Real.exp_neg,pow_succ] at he
  field_simp [Real.pi_pos,Real.exp_pos] at he
  linarith only [he]

end Holland.Supplement.PrimitivePotential
