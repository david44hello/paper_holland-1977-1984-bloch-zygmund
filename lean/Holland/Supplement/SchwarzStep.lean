-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Holland.Counterexample.PoissonNecessity
public import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Tactic

/-! # The Schwarz derivative formula and its radial estimate in the proof of Lemma 2.1(a) -/

@[expose] public noncomputable section

namespace Holland.Supplement.SchwarzStep

open Complex Metric Set MeasureTheory Filter Real
open scoped Topology

/-- Schwarz extension of the boundary real part. The imaginary integration
constant disappears on differentiation. -/
def extension (F : ℂ → ℂ) (R : ℝ) (w : ℂ) :=
  circleAverage (fun ζ => herglotzRieszKernel 0 w ζ • ((F ζ).re : ℂ)) 0 R

private theorem off_circle {R : ℝ} (hp : 0 < R) {z : ℂ} (hz : z ∈ ball 0 R) :
    z ∉ sphere 0 |R| := by
  rw [abs_of_pos hp]
  intro he
  exact (Metric.mem_ball.mp hz).ne (Metric.mem_sphere.mp he)

theorem schwarz_derivative {F : ℂ → ℂ} {R : ℝ} (hp : 0 < R)
    (hf : DiffContOnCl ℂ F (ball 0 R)) {w : ℂ} (hw : w ∈ ball 0 R) :
    HasDerivAt F (circleAverage (fun ζ => (2*ζ/(ζ-w)^2) • ((F ζ).re : ℂ)) 0 R) w := by
  have hFc : ContinuousOn F (sphere 0 R) := by
    apply hf.2.mono
    rw [closure_ball 0 hp.ne']
    exact sphere_subset_closedBall
  have hr : CircleIntegrable (fun ζ => (F ζ).re) 0 R :=
    (continuous_re.comp_continuousOn hFc).circleIntegrable hp.le
  have hc : CircleIntegrable (fun ζ => ((F ζ).re : ℂ)) 0 R :=
    (continuous_ofReal.comp_continuousOn (continuous_re.comp_continuousOn hFc)).circleIntegrable hp.le
  have hExt : AnalyticOnNhd ℂ (extension F R) (ball 0 R) :=
    (analyticOnNhd_circleAverage_herglotzRieszKernel_smul hc).mono (fun _ hz => off_circle hp hz)
  have same_re (z : ℂ) (hz : z ∈ ball 0 R) : (extension F R z).re = (F z).re := by
    rw [extension,re_circleAverage_herglotzRieszKernel_smul hr (off_circle hp hz)]
    have ht : CircleIntegrable ((re ∘ herglotzRieszKernel 0 z) • F) 0 R :=
      (hFc.circleIntegrable hp.le).continuousOn_smul
        (continuous_re.comp_continuousOn (continuousOn_herglotzRieszKernel_sphere (off_circle hp hz)))
    calc
      _ = circleAverage (reCLM ∘ ((re ∘ herglotzRieszKernel 0 z) • F)) 0 R := by
        apply circleAverage_congr_sphere
        intro ζ _
        simp [Function.comp_def,Pi.smul_apply,Complex.real_smul,Complex.mul_re]
      _ = _ := by rw [reCLM.circleAverage_comp_comm ht,hf.circleAverage_re_herglotzRieszKernel_smul hz]; rfl
  have hdiff : AnalyticOnNhd ℂ (fun z => F z-extension F R z) (ball 0 R) :=
    (hf.1.analyticOnNhd isOpen_ball).sub hExt
  obtain ⟨c,hcst⟩ := hdiff.eq_const_of_re_eq_const (c₀ := 0)
    (fun z hz => by simp only [Complex.sub_re,same_re z hz,sub_self]) isOpen_ball (isConnected_ball hp)
  have he : F =ᶠ[𝓝 w] (fun z => extension F R z + c) := by
    filter_upwards [isOpen_ball.mem_nhds hw] with z hz
    exact (sub_eq_iff_eq_add.mp (hcst z hz)).trans (add_comm _ _)
  exact ((hasDerivAt_circleAverage_herglotzRieszKernel_smul hc (off_circle hp hw)).add_const c).congr_of_eventuallyEq he

/-- The averaged squared Cauchy denominator has the exact Poisson normalization. -/
theorem derivative_bound {F : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hf : DiffContOnCl ℂ F (ball 0 R)) {w : ℂ} (hw : w ∈ ball 0 R)
    {B : ℝ} (hB : ∀ ζ ∈ sphere (0:ℂ) R, |(F ζ).re| ≤ B) :
    ‖deriv F w‖ ≤ B * (2*R/(R^2-‖w‖^2)) := by
  have hn : ‖w‖ < R := by simpa using hw
  have hp : 0 < R^2-‖w‖^2 := by nlinarith [sq_lt_sq' (by linarith [norm_nonneg w]) hn]
  let C := B*(2*R/(R^2-‖w‖^2))
  let K := fun ζ => poissonKernel 0 w ζ
  have kcont : ContinuousOn K (sphere (0:ℂ) R) := by
    simp only [K,poissonKernel_def,sub_zero]
    change ContinuousOn (fun z : ℂ => (‖z‖^2 - ‖w‖^2) / ‖z-w‖^2) _
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro z hz
    apply pow_ne_zero
    apply norm_ne_zero_iff.mpr
    simpa only [sub_zero,sub_ne_zero] using (show z ≠ w from fun he =>
      off_circle hR hw (by simpa [← he,abs_of_pos hR] using hz))
  have normed : circleAverage K 0 R = 1 := by
    have hconst : DiffContOnCl ℂ (fun _ : ℂ => (1:ℂ)) (ball 0 R) := ⟨differentiableOn_const _, continuousOn_const⟩
    have he := hconst.circleAverage_poissonKernel_smul hw
    have hfun : poissonKernel 0 w • (fun _ : ℂ => (1:ℂ)) = (fun ζ => ((K ζ : ℝ):ℂ)) := by
      funext ζ; simp [K,Complex.real_smul]
    rw [hfun] at he
    have heq : circleAverage (fun ζ => ((K ζ : ℝ):ℂ)) 0 R = ((circleAverage K 0 R : ℝ) : ℂ) :=
      Complex.ofRealCLM.circleAverage_comp_comm (kcont.circleIntegrable hR.le)
    rw [heq] at he
    exact Complex.ofReal_inj.mp (by simpa only [Complex.ofReal_one] using he)
  let g := fun ζ => (2*ζ/(ζ-w)^2) • ((F ζ).re : ℂ)
  have hc : ContinuousOn F (sphere 0 R) := hf.2.mono (by rw [closure_ball 0 hR.ne']; exact sphere_subset_closedBall)
  have hc' : ContinuousOn g (sphere 0 R) := by
    change ContinuousOn (fun ζ : ℂ => (2*ζ/(ζ-w)^2) * ((F ζ).re : ℂ)) _
    apply ContinuousOn.mul _ (continuous_ofReal.comp_continuousOn (continuous_re.comp_continuousOn hc))
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro z hz
    exact pow_ne_zero _ (sub_ne_zero.mpr (fun he => off_circle hR hw (by simpa [← he,abs_of_pos hR] using hz)))
  rw [(schwarz_derivative hR hf hw).deriv]
  refine (norm_circleAverage_le_circleAverage_norm.trans ?_ : ‖circleAverage g 0 R‖ ≤ _)
  calc
    _ ≤ circleAverage (fun ζ => C * K ζ) 0 R := by
      apply circleAverage_mono (hc'.norm.circleIntegrable hR.le)
        ((continuousOn_const.mul kcont).circleIntegrable hR.le)
      intro ζ hζ
      rw [abs_of_pos hR] at hζ
      have hz : ‖ζ‖ = R := by simpa using hζ
      change ‖(2*ζ/(ζ-w)^2) • ((F ζ).re : ℂ)‖ ≤ _
      rw [norm_smul,norm_div,norm_mul,norm_pow,hz,Complex.norm_real,Real.norm_eq_abs]
      norm_num only [Complex.norm_ofNat]
      calc
        _ ≤ 2*R/‖ζ-w‖^2 * B := mul_le_mul_of_nonneg_left (hB ζ hζ) (by positivity)
        _ = _ := by
          change _ = C * K ζ
          simp only [C,K,poissonKernel_def,sub_zero,hz]
          field_simp [hp.ne'] <;> ring
    _ = _ := by change circleAverage (fun ζ => C • K ζ) 0 R = C; rw [circleAverage_fun_smul,normed,smul_eq_mul,mul_one]

/-- Apply Schwarz to -iΦ on the intermediate circle of radius (1+ρ)/2. -/
theorem midpoint_estimate {Φ : ℂ → ℂ} {ρ A : ℝ} (hρ : ρ ∈ Ico 0 1) (hA : 0 ≤ A)
    (hΦ : DifferentiableOn ℂ Φ (ball 0 1))
    (hb : ∀ ζ ∈ sphere (0:ℂ) ((1+ρ)/2), |(Φ ζ).im| ≤ (5*π/4)*A/(1-(1+ρ)/2)) :
    ‖deriv Φ (ρ:ℂ)‖ ≤ 10*π*A/(1-ρ)^2 := by
  let R := (1+ρ)/2
  have hR : 0 < R := by dsimp [R]; linarith [hρ.1]
  have hR1 : R < 1 := by dsimp [R]; linarith [hρ.2]
  have hw : (ρ:ℂ) ∈ ball 0 R := by simpa [R,Real.norm_eq_abs,abs_of_nonneg hρ.1] using
    (show ρ < (1+ρ)/2 by linarith [hρ.2])
  let f := fun z => -I * Φ z
  have hD : DiffContOnCl ℂ f (ball 0 R) :=
    ⟨((differentiableOn_const (-I)).mul hΦ).mono (ball_subset_ball hR1.le),
      (continuousOn_const.mul hΦ.continuousOn).mono (by rw [closure_ball 0 hR.ne']; exact closedBall_subset_ball hR1)⟩
  have he := derivative_bound hR hD hw (fun ζ hz => by simpa [f,Complex.mul_re] using hb ζ hz)
  have dh := (hΦ _ (ball_subset_ball hR1.le hw)).differentiableAt (isOpen_ball.mem_nhds (ball_subset_ball hR1.le hw))
  change ‖deriv (fun z => -I * Φ z) (ρ:ℂ)‖ ≤ _ at he
  rw [(dh.hasDerivAt.const_mul (-I)).deriv,norm_mul,norm_neg,norm_I,one_mul] at he
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hρ.1] at he
  refine he.trans ?_
  have hd : 0 < 1-ρ := sub_pos.mpr hρ.2
  have hsum : 0 < R+ρ := by linarith [hρ.1]
  have hfac : R^2-ρ^2 = (1-ρ)/2*(R+ρ) := by dsimp [R]; ring
  have hgap : 1-R = (1-ρ)/2 := by dsimp [R]; ring
  change (5*π/4)*A/(1-R)*(2*R/(R^2-ρ^2)) ≤ _
  rw [hgap,hfac]
  calc
    _ = (10*π*A/(1-ρ)^2) * (R/(R+ρ)) := by field_simp [hd.ne',hsum.ne']; ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one hsum).2 (by linarith [hρ.1]))

end Holland.Supplement.SchwarzStep
