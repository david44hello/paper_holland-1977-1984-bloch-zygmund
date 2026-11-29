-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Holland.Supplement.AngularNecessity
import Mathlib.Tactic

/-! # The little-Zygmund converse using the printed Poisson and Schwarz argument -/

@[expose] public noncomputable section
namespace Holland.Supplement.PrimitivePotential

open MeasureTheory Set Filter Complex Metric Holland.Counterexample Holland.Counterexample.SignedDyadic
open Holland.Counterexample.PoissonNecessity Holland.Supplement.PoissonConvolution
open scoped Topology Real

/-- Small differences use the weighted curvature integral. For the remaining
angles the kernel curvature is uniformly bounded by a constant times 1-r. -/
private theorem split_curvature {u : ℝ → ℝ} (hu : Continuous u)
    (hper : Function.Periodic u (2*π)) {B A η r : ℝ} (hB : ∀ θ, |u θ| ≤ B)
    (hA : 0 ≤ A) (hη : 0 < η) (hr : r ∈ Ico (1/2:ℝ) 1)
    (hnear : ∀ θ t, 0 < t → t < η → |Holland.secondDifference u θ t| ≤ A*t)
    (θ : ℝ) :
    |deriv (deriv (mean (kernel r) u)) θ| ≤
      (5*π/4)*A/(1-r) + (10*π^4*B/η^4)*(1-r) := by
  have h0 : r ∈ Ico (0:ℝ) 1 := ⟨by linarith [hr.1],hr.2⟩
  have hd := sub_pos.mpr hr.2
  have hb0 := (abs_nonneg _).trans (hB 0)
  let C := 20*π^4*B/η^4*(1-r)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let b := fun t => |second r t * Holland.secondDifference u θ t|
  have hb : Continuous b := by
    unfold b Holland.secondDifference
    exact ((continuous_second h0).mul (((hu.comp ((continuous_const (y := θ)).add continuous_id)).add
      (hu.comp ((continuous_const (y := θ)).sub continuous_id))).sub continuous_const)).abs
  have be (t : ℝ) : b (-t) = b t := by
    simp only [b,second_even,Holland.secondDifference,← sub_eq_add_neg,sub_neg_eq_add]
    ring_nf
  have hev : (∫ t in -π..π, b t) = 2*∫ t in 0..π, b t := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hb.intervalIntegrable (μ := volume) (-π) 0)
      (hb.intervalIntegrable (μ := volume) 0 π)]
    have h := intervalIntegral.integral_comp_neg (a := (0:ℝ)) (b := π) b
    simp only [be,neg_zero] at h
    rw [← h]; ring
  have point (t : ℝ) (ht : t ∈ Ioo 0 π) : b t ≤ A*(t*|second r t|)+C := by
    rw [show b t = |second r t| * |Holland.secondDifference u θ t| from abs_mul _ _]
    by_cases hn : t < η
    · have h := mul_le_mul_of_nonneg_left (hnear θ t ht.1 hn) (abs_nonneg (second r t))
      linarith
    · have hu' : |Holland.secondDifference u θ t| ≤ 4*B := by
        unfold Holland.secondDifference
        calc
          _ ≤ |u (θ+t) + u (θ-t)| + |2*u θ| := abs_sub ..
          _ ≤ 4*B := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith [abs_add_le (u (θ+t)) (u (θ-t)),hB (θ+t),hB (θ-t),hB θ]
      have bound := mul_le_mul (far_second hr hη ⟨le_of_not_gt hn,ht.2.le⟩) hu'
        (abs_nonneg _) (by positivity)
      have he : (5*π^4/η^4*(1-r))*(4*B) = C := by dsimp [C]; ring
      rw [he] at bound
      exact bound.trans (le_add_of_nonneg_left (by positivity [ht.1]))
  have hw : Continuous (fun t : ℝ => A*(t*|second r t|)) :=
    continuous_const.mul (continuous_id.mul (continuous_second h0).abs)
  have hint := intervalIntegral.integral_mono_on_of_le_Ioo Real.pi_pos.le (hb.intervalIntegrable (μ := volume) 0 π)
    ((hw.add continuous_const).intervalIntegrable ..) point
  change (∫ t in 0..π, b t) ≤ ∫ t in 0..π, A*(t*|second r t|)+C at hint
  rw [intervalIntegral.integral_add (hw.intervalIntegrable ..) intervalIntegrable_const,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const,sub_zero,smul_eq_mul] at hint
  have hmain := mul_le_mul_of_nonneg_left (integral_weighted_abs_second_le h0) hA
  rw [symmetric_curvature h0 hu hper,abs_mul,abs_of_pos (by positivity : 0 < (4*π)⁻¹)]
  have hnorm := intervalIntegral.abs_integral_le_integral_abs (μ := volume)
    (f := fun t => second r t * Holland.secondDifference u θ t) (show -π ≤ π by linarith [Real.pi_pos])
  change _ ≤ ∫ t in -π..π, b t at hnorm
  rw [hev] at hnorm
  calc
    _ ≤ (4*π)⁻¹*(2*(A*(5*π^2/(2*(1-r)))+π*C)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith only [hnorm,hint,hmain]
    _ = _ := by dsimp [C]; field_simp [Real.pi_ne_zero,hd.ne',hη.ne']; ring

/-- Uniform little-o estimate for the imaginary part on each circle. -/
theorem little_imag_bound (s : Signed) (hz : SignedDyadic.LittleZygmund s)
    {A : ℝ} (hA : 0 < A) :
    ∃ a ∈ Ico (0:ℝ) 1, ∀ r ∈ Ico a 1, ∀ θ : ℝ,
      |(Φ s ((r:ℂ)*wave θ)).im| ≤ (5*π/4)*A/(1-r) := by
  let u := fun t => U s (phase t)
  have huT : Continuous (U s) := (continuous_W s hz.1).sub continuous_const
  obtain ⟨B,hB⟩ := isCompact_univ.bddAbove_image huT.abs.continuousOn
  have huB (t : ℝ) : |u t| ≤ B := hB ⟨phase t,Set.mem_univ _,rfl⟩
  have hB0 := (abs_nonneg _).trans (huB 0)
  have hcont : Continuous u := huT.comp ((AddCircle.continuous_mk' 1).comp (continuous_id.div_const _))
  have hper : Function.Periodic u (2*π) := by
    intro t; dsimp [u]; rw [phase_add]
    have he : phase (2*π) = 0 := by
      simp only [phase,div_self (by positivity : 2*π ≠ 0)]
      exact AddCircle.coe_period (1:ℝ)
    rw [he,add_zero]
  have hu (x t : ℝ) : Holland.secondDifference u x t = Holland.secondDifference (radianPrimitive s) x t := by
    simp only [u,U,Holland.secondDifference,primitive_eq]; ring
  obtain ⟨η,hη,hsmall⟩ := hz.2 (A/2) (by positivity)
  let D := 10*π^4*B/η^4
  have hD : 0 ≤ D := by dsimp [D]; positivity
  let d := min (1/2:ℝ) ((5*π/4)*(A/2)/(D+1))
  have hd : 0 < d := lt_min (by norm_num) (by positivity)
  have hd1 : d ≤ 1/2 := min_le_left ..
  refine ⟨1-d,⟨by linarith,by linarith⟩,?_⟩
  intro r hr θ
  have hr' : r ∈ Ico (1/2:ℝ) 1 := ⟨by linarith [hr.1],hr.2⟩
  have hgap := sub_pos.mpr hr.2
  have hbound := split_curvature hcont hper huB (show 0 ≤ A/2 by positivity) hη hr'
    (fun x t ht ht' => by rw [hu]; exact hsmall x t ht ht') θ
  rw [← imag_Φ_eq s hz.1 ⟨by linarith [hr'.1],hr.2⟩ θ,abs_neg] at hbound
  have hsum : (1-r)*(D+1) ≤ (5*π/4)*(A/2) := by
    apply (le_div_iff₀ (by linarith : 0 < D+1)).mp
    exact (show 1-r ≤ d by linarith [hr.1]).trans (min_le_right ..)
  have hfar : D*(1-r)*(1-r) ≤ (1-r)*(D+1) := by
    calc
      _ ≤ D*(1-r)*1 := mul_le_mul_of_nonneg_left (by linarith [hr'.1]) (by positivity)
      _ ≤ _ := by nlinarith
  apply hbound.trans
  change (5*π/4)*(A/2)/(1-r) + D*(1-r) ≤ _
  apply (le_div_iff₀ hgap).2
  rw [add_mul,div_mul_cancel₀ _ hgap.ne']
  nlinarith only [hsum,hfar]

/-- The supremum is over the entire circle at radius r. -/
theorem imaginary_circle_limit (s : Signed) (hz : SignedDyadic.LittleZygmund s) :
    Tendsto (fun r : ℝ => (1-r) * ⨆ θ : ℝ, |(Φ s ((r:ℂ)*wave θ)).im|)
      (𝓝[<] 1) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let A := (ε/2)/(5*π/4)
  have hA : 0 < A := by dsimp [A]; positivity
  obtain ⟨a,ha,h⟩ := little_imag_bound s hz hA
  have hlo : ∀ᶠ r : ℝ in 𝓝[<] 1, a < r := mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ha.2)
  have hhi : ∀ᶠ r : ℝ in 𝓝[<] 1, r < 1 := self_mem_nhdsWithin
  filter_upwards [hlo,hhi] with r hr hr1
  let g (θ : ℝ) := |(Φ s ((r:ℂ)*wave θ)).im|
  have hθ : ∀ θ, g θ ≤ (5*π/4)*A/(1-r) := h r ⟨hr.le,hr1⟩
  have hb : BddAbove (range g) := ⟨_,forall_mem_range.mpr hθ⟩
  have h0 : 0 ≤ ⨆ θ, g θ := (abs_nonneg _).trans (le_ciSup hb (0:ℝ))
  have hg := sub_pos.mpr hr1
  change dist ((1-r)*(⨆ θ, g θ)) 0 < ε
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (mul_nonneg hg.le h0)]
  calc
    _ ≤ (1-r)*((5*π/4)*A/(1-r)) := mul_le_mul_of_nonneg_left (ciSup_le hθ) hg.le
    _ = ε/2 := by dsimp [A]; field_simp [hg.ne',Real.pi_ne_zero]
    _ < ε := by linarith

private theorem diff_Φ (s : Signed) (hs : Atomless s) : DifferentiableOn ℂ (Φ s) disc := by
  have h {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f disc) : DifferentiableOn ℂ (euler f) disc :=
    differentiableOn_id.mul (hf.analyticOnNhd Metric.isOpen_ball).deriv.differentiableOn
  exact h (h (differentiable_H s hs))

/-- Schwarz's derivative estimate on the midpoint circle transfers the uniform
little-o estimate to the derivative on the positive radius. -/
theorem little_derivative_bound (s : Signed) (hz : SignedDyadic.LittleZygmund s)
    {C : ℝ} (hC : 0 < C) :
    ∃ a ∈ Ico (0:ℝ) 1, ∀ ρ ∈ Ico a 1, ‖deriv (Φ s) (ρ:ℂ)‖ ≤ C/(1-ρ)^2 := by
  let A := C/(10*π)
  have hA : 0 < A := by dsimp [A]; positivity
  obtain ⟨a,ha,h⟩ := little_imag_bound s hz hA
  refine ⟨a,ha,?_⟩
  intro ρ hρ
  have H := SchwarzStep.midpoint_estimate (Φ := Φ s) (A := A)
    (show ρ ∈ Ico (0:ℝ) 1 from ⟨ha.1.trans hρ.1,hρ.2⟩) hA.le (diff_Φ s hz.1) (by
      intro ζ hζ
      have hnorm : ‖ζ‖ = (1+ρ)/2 := by simpa using hζ
      have he : (((1+ρ)/2:ℝ):ℂ)*wave ζ.arg = ζ := by
        rw [← hnorm]; exact Complex.norm_mul_exp_arg_mul_I ζ
      simpa only [he] using h ((1+ρ)/2) ⟨by linarith [hρ.1,hρ.2],by linarith [hρ.2]⟩ ζ.arg)
  dsimp only [A] at H
  rwa [show 10*π*(C/(10*π)) = C by field_simp [Real.pi_ne_zero]] at H

private theorem radial_increment {F : ℂ → ℂ} (hf : DifferentiableOn ℂ F disc) {a r C : ℝ}
    (ha : 0 ≤ a) (har : a ≤ r) (hr : r < 1) (hC : 0 ≤ C)
    (hd : ∀ t ∈ Ico a 1, ‖deriv F (t:ℂ)‖ ≤ C/(1-t)^2) :
    ‖F (r:ℂ)‖ ≤ ‖F (a:ℂ)‖ + C/(1-r) := by
  have sub (t : ℝ) (ht : t ∈ uIcc a r) : t ∈ Icc a r := by rwa [uIcc_of_le har] at ht
  have mem (t : ℝ) (ht : t ∈ uIcc a r) : (t:ℂ) ∈ disc := by
    have h := sub t ht
    simpa [disc,Real.norm_eq_abs,abs_of_nonneg (ha.trans h.1)] using h.2.trans_lt hr
  have hdf := (hf.analyticOnNhd Metric.isOpen_ball).deriv.differentiableOn.continuousOn
  have hi : IntervalIntegrable (fun t : ℝ => deriv F (t:ℂ)) volume a r :=
    (hdf.comp Complex.continuous_ofReal.continuousOn mem).intervalIntegrable
  have hreal (t : ℝ) (ht : t ∈ uIcc a r) :
      HasDerivAt (fun t : ℝ => F (t:ℂ)) (deriv F (t:ℂ)) t :=
    ((hf _ (mem t ht)).differentiableAt (Metric.isOpen_ball.mem_nhds (mem t ht))).hasDerivAt.comp_ofReal
  have hcoeff (t : ℝ) (ht : t ∈ uIcc a r) :
      HasDerivAt (fun t : ℝ => C/(1-t)) (C/(1-t)^2) t := by
    have ht1 := (sub t ht).2.trans_lt hr
    convert (hasDerivAt_const t C).div ((hasDerivAt_id t).const_sub 1) (sub_pos.mpr ht1).ne' using 1
    · rfl
    · simp [id_eq]
  have hiC : IntervalIntegrable (fun t : ℝ => C/(1-t)^2) volume a r := by
    apply ContinuousOn.intervalIntegrable
    exact continuousOn_const.div ((continuous_const.sub continuous_id).pow 2).continuousOn
      (fun t ht => pow_ne_zero _ (sub_pos.mpr ((sub t ht).2.trans_lt hr)).ne')
  have hint := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) (f := fun t : ℝ => deriv F (t:ℂ))
    har (Eventually.of_forall fun t ht => hd t ⟨ht.1.le,ht.2.trans_lt hr⟩) hiC
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hreal hi,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hcoeff hiC] at hint
  have hn := norm_sub_le (F (r:ℂ)-F (a:ℂ)) (-F (a:ℂ))
  rw [sub_neg_eq_add,sub_add_cancel,norm_neg] at hn
  linarith [div_nonneg hC (sub_pos.mpr (har.trans_lt hr)).le]

/-- The fixed prefix of the radial integral vanishes after multiplication by
1-r; on its tail the constant in the Schwarz estimate is arbitrarily small. -/
theorem radial_little_limit (s : Signed) (hz : SignedDyadic.LittleZygmund s) :
    Tendsto (fun r : ℝ => ((1-r:ℝ):ℂ)*Φ s (r:ℂ)) (𝓝[<] 1) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨a,ha,h⟩ := little_derivative_bound s hz (show 0 < ε/2 by positivity)
  let M := ‖Φ s (a:ℂ)‖
  have ht : Tendsto (fun r : ℝ => (1-r)*M) (𝓝[<] 1) (𝓝 0) := by
    have hh : Continuous (fun r : ℝ => (1-r)*M) := by fun_prop
    simpa using (hh.continuousWithinAt (s := Iio (1:ℝ)) (x := (1:ℝ))).tendsto
  have hlo : ∀ᶠ r : ℝ in 𝓝[<] 1, a < r := mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ha.2)
  have hhi : ∀ᶠ r : ℝ in 𝓝[<] 1, r < 1 := self_mem_nhdsWithin
  filter_upwards [hlo,hhi,ht.eventually_lt_const (show 0 < ε/2 by positivity)] with r hr hr1 hsmall
  have hg := sub_pos.mpr hr1
  have hnorm := radial_increment (diff_Φ s hz.1) ha.1 hr.le hr1 (by positivity) h
  rw [dist_zero_right,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hg]
  calc
    _ ≤ (1-r)*(M + (ε/2)/(1-r)) := mul_le_mul_of_nonneg_left hnorm hg.le
    _ = (1-r)*M+ε/2 := by field_simp [hg.ne']
    _ < ε := by linarith

theorem sampled_little_blocks (s : Signed) (hz : SignedDyadic.LittleZygmund s) (hc : Nonnegative s) :
    Tendsto (blocks s) atTop (𝓝 0) := by
  have hp (k : ℕ) : 0 < 1-radius k := by rw [radius,sub_sub_cancel]; positivity
  have hrad : Tendsto radius atTop (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun k => by
      exact (sub_pos.mp (hp k) : radius k < 1)⟩
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num)).mul_const (1/2:ℝ)
    have he (k : ℕ) : radius k = 1-(1/2:ℝ)^k*(1/2) := by
      simp [radius,pow_succ,one_div,inv_pow,mul_comm]
    simp_rw [show radius = fun k : ℕ => 1-(1/2:ℝ)^k*(1/2) from funext he]
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub ht
  have hlim := ((radial_little_limit s hz).comp hrad).norm.const_mul (2*π/Real.exp (-1))
  have hu : Tendsto (fun k : ℕ => (2*π/Real.exp (-1))*‖((1-radius k:ℝ):ℂ)*Φ s (radius k:ℂ)‖) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, norm_zero, mul_zero] using hlim
  apply squeeze_zero (blocks_nonneg s) _ hu
  intro k
  have h := mul_le_mul_of_nonneg_left (sampled_block s hz.1 hc k) (hp k).le
  have weight : (1-radius k)*((2:ℝ)^k*Real.exp (-1)/π) = Real.exp (-1)/(2*π) := by
    rw [radius,sub_sub_cancel,pow_succ]; field_simp [Real.pi_ne_zero]
  rw [← mul_assoc,weight] at h
  have hn := mul_le_mul_of_nonneg_left (Complex.re_le_norm (Φ s (radius k:ℂ))) (hp k).le
  have hfinal := h.trans hn
  change blocks s k ≤ (2*π/Real.exp (-1))*‖((1-radius k:ℝ):ℂ)*Φ s (radius k:ℂ)‖
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hp k)]
  calc
    _ = (2*π/Real.exp (-1))*(Real.exp (-1)/(2*π)*blocks s k) := by field_simp [Real.exp_ne_zero,Real.pi_ne_zero]
    _ ≤ _ := mul_le_mul_of_nonneg_left hfinal (by positivity)

end Holland.Supplement.PrimitivePotential
