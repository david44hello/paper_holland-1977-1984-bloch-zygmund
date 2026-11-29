-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Holland.Counterexample.GreenIdentity
public import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.Complex.Isometry
import all Holland.Counterexample.GreenAngular
import Mathlib.Tactic

/-! # The finite-radius Green identity for real C² functions

The real Hessian has the same trace in the orthonormal frame (w, I w)
as in (1, I). The derivative of the angular current cancels the tangential
term after integration over the period-one circle.
-/

@[expose] public noncomputable section
namespace Holland.Counterexample.Green

open MeasureTheory Set Filter Complex
open scoped Topology Real

local instance : IsProbabilityMeasure haar := by unfold haar; infer_instance

private abbrev Hess (g : ℂ → ℝ) := fderiv ℝ (fderiv ℝ g)

private theorem trace_rotated (g : ℂ → ℝ) (z : ℂ) (x : Torus) :
    Laplacian.laplacian g z =
      Hess g z (fourier 1 x) (fourier 1 x) +
      Hess g z (I * fourier 1 x) (I * fourier 1 x) := by
  have he := congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis g
    (Complex.orthonormalBasisOneI.map (rotation (AddCircle.toCircle x)))) z
  simpa [Fin.sum_univ_two, iteratedFDeriv_two_apply, OrthonormalBasis.map_apply,
    rotation_apply, fourier_one, mul_comm I, Hess] using he

private def gField (g : ℂ → ℝ) (r : ℝ) (x : Torus) := g (point r x)
private def gVel (g : ℂ → ℝ) (r : ℝ) (x : Torus) := fderiv ℝ g (point r x) (fourier 1 x)
private def gFlux (g : ℂ → ℝ) (r : ℝ) (x : Torus) :=
  gVel g r x + r * Hess g (point r x) (fourier 1 x) (fourier 1 x)
private def gLap (g : ℂ → ℝ) (r : ℝ) (x : Torus) := Laplacian.laplacian g (point r x)
private def gCurrent (g : ℂ → ℝ) (r : ℝ) (x : Torus) := -fderiv ℝ g (point r x) (I * fourier 1 x)

variable {g : ℂ → ℝ} (hg : ContDiffOn ℝ 2 g disc)
include hg

private theorem g_c1 : ContDiffOn ℝ 1 (fderiv ℝ g) disc :=
  hg.fderiv_of_isOpen Metric.isOpen_ball (by norm_num)

private theorem g_deriv {z : ℂ} (hz : z ∈ disc) : HasFDerivAt g (fderiv ℝ g z) z :=
  ((hg.differentiableOn (by norm_num) z hz).differentiableAt (Metric.isOpen_ball.mem_nhds hz)).hasFDerivAt

private theorem g_grad_deriv {z : ℂ} (hz : z ∈ disc) : HasFDerivAt (fderiv ℝ g) (Hess g z) z :=
  (((g_c1 hg).differentiableOn (by norm_num) z hz).differentiableAt
    (Metric.isOpen_ball.mem_nhds hz)).hasFDerivAt

private theorem g_radial {r : ℝ} (hr : r ∈ domain) (x : Torus) :
    HasDerivAt (fun y => gField g y x) (gVel g r x) r :=
  (g_deriv hg (point_mem hr x)).comp_hasDerivAt r (radial_point r x)

private theorem g_radial_flux {r : ℝ} (hr : r ∈ domain) (x : Torus) :
    HasDerivAt (fun y => y*gVel g y x) (gFlux g r x) r := by
  have hd := (g_grad_deriv hg (point_mem hr x)).comp_hasDerivAt r (radial_point r x)
  have hv := hd.clm_apply (hasDerivAt_const r (fourier 1 x))
  have hprod := (hasDerivAt_id r).mul hv
  change HasDerivAt (fun y : ℝ => y*gVel g y x)
    (1*gVel g r x + r*(Hess g (point r x) (fourier 1 x) (fourier 1 x) +
      fderiv ℝ g (point r x) 0)) r at hprod
  rw [one_mul, map_zero, add_zero] at hprod
  exact hprod

private theorem g_angular {r : ℝ} (hr : r ∈ domain) (t : ℝ) :
    HasDerivAt (fun y : ℝ => gCurrent g r (y:Torus))
      ((2*π)*(gFlux g r (t:Torus) - r*gLap g r (t:Torus))) t := by
  let x : Torus := t
  let w := fourier 1 x
  let iw := I*w
  let c := 2*π
  have hw : HasDerivAt (fun y : ℝ => fourier 1 (y:Torus)) (c • iw) t := by
    rw [show c • iw = ((2*π:ℝ):ℂ) * I * fourier 1 (t:Torus) by
      simp only [c,iw,w,x,Complex.real_smul]; ring]
    exact circle_deriv t
  have hp : HasDerivAt (fun y : ℝ => point r (y:Torus)) ((r*c) • iw) t := by
    rw [show (r*c) • iw = (r:ℂ)*(c • iw) by
      simp only [Complex.real_smul,Complex.ofReal_mul]; ring]
    exact hw.const_mul (r:ℂ)
  have hrot : I*(c • iw) = (-c) • w := by
    calc
      _ = (c:ℂ)*(I*I)*w := by simp only [Complex.real_smul,iw]; ring
      _ = _ := by simp [Complex.real_smul]
  have hwi : HasDerivAt (fun y : ℝ => I * fourier 1 (y:Torus)) ((-c) • w) t := by
    rw [← hrot]
    exact hw.const_mul I
  have hd := (g_grad_deriv hg (point_mem hr x)).comp_hasDerivAt t hp
  have hj := (hd.clm_apply hwi).neg
  change HasDerivAt _ (c*(gFlux g r x - r*gLap g r x)) t
  have he : c*(gFlux g r x - r*gLap g r x) =
      -(Hess g (point r x) ((r*c) • iw) iw + fderiv ℝ g (point r x) ((-c) • w)) := by
    rw [gFlux,gVel,gLap,trace_rotated g (point r x) x]
    change c*(fderiv ℝ g (point r x) w + r*Hess g (point r x) w w -
      r*(Hess g (point r x) w w + Hess g (point r x) iw iw)) = _
    simp only [map_smul,smul_apply,smul_eq_mul]
    ring
  rw [he]
  exact hj

private theorem g_joint {r : ℝ} (hr : r ∈ domain) (x : Torus) :
    ContinuousAt (gField g).uncurry (r,x) ∧ ContinuousAt (gVel g).uncurry (r,x) ∧
    ContinuousAt (gFlux g).uncurry (r,x) ∧ ContinuousAt (gLap g).uncurry (r,x) := by
  have hz := point_mem hr x
  have hpt : ContinuousAt point.uncurry (r,x) :=
    (Complex.continuous_ofReal.continuousAt.comp continuousAt_fst).mul
      ((fourier 1).continuous.continuousAt.comp continuousAt_snd)
  have hw : ContinuousAt (fun q : ℝ × Torus => fourier 1 q.2) (r,x) :=
    (fourier 1).continuous.continuousAt.comp continuousAt_snd
  have hiw : ContinuousAt (fun q : ℝ × Torus => I * fourier 1 q.2) (r,x) := continuousAt_const.mul hw
  have hH : ContinuousAt (Hess g) (point r x) :=
    ((g_c1 hg).continuousOn_fderiv_of_isOpen Metric.isOpen_ball (by norm_num) _ hz).continuousAt
      (Metric.isOpen_ball.mem_nhds hz)
  have H := hH.comp (f := point.uncurry) hpt
  have D := (g_grad_deriv hg hz).continuousAt.comp (f := point.uncurry) hpt
  have hv : ContinuousAt (gVel g).uncurry (r,x) := D.clm_apply hw
  refine ⟨(g_deriv hg hz).continuousAt.comp (f := point.uncurry) hpt,hv,
    hv.add (continuousAt_fst.mul ((H.clm_apply hw).clm_apply hw)),?_⟩
  change ContinuousAt (fun q : ℝ × Torus => Laplacian.laplacian g (point q.1 q.2)) (r,x)
  have he : (fun q : ℝ × Torus => Laplacian.laplacian g (point q.1 q.2)) =
      fun q => Hess g (point q.1 q.2) (fourier 1 q.2) (fourier 1 q.2) +
        Hess g (point q.1 q.2) (I * fourier 1 q.2) (I * fourier 1 q.2) :=
    funext fun q => trace_rotated g _ _
  rw [he]
  exact ((H.clm_apply hw).clm_apply hw).add ((H.clm_apply hiw).clm_apply hiw)

private theorem g_angular_integral {r : ℝ} (hr : r ∈ domain) :
    ∫ x, gFlux g r x ∂haar = r * ∫ x, gLap g r x ∂haar := by
  let f := fun x => (2*π)*(gFlux g r x - r*gLap g r x)
  have h₁ : Continuous (gFlux g r) := slice (fun _ hy x => (g_joint hg hy x).2.2.1) hr
  have h₂ : Continuous (gLap g r) := slice (fun _ hy x => (g_joint hg hy x).2.2.2) hr
  have hc : Continuous f := continuous_const.mul (h₁.sub (continuous_const.mul h₂))
  have hder (t : ℝ) : HasDerivAt (fun y : ℝ => gCurrent g r (y:Torus)) (f (t:Torus)) t :=
    g_angular hg hr t
  have tip : ((1:ℝ):Torus) = 0 := AddCircle.coe_period (1:ℝ)
  have hpi : ∫ t in (0:ℝ)..1, f (t:Torus) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hder t)
      ((hc.comp (AddCircle.continuous_mk' (p := (1:ℝ)))).intervalIntegrable _ _),
      tip,AddCircle.coe_zero,sub_self]
  have hvol : haar = (volume : Measure Torus) := by
    simpa [haar] using (AddCircle.volume_eq_smul_haarAddCircle (T := (1:ℝ))).symm
  have h0 : (∫ x, f x ∂haar) = 0 := by
    rw [hvol, ← AddCircle.intervalIntegral_preimage 1 0 f, zero_add]
    exact hpi
  have hi₁ := h₁.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _) (μ := haar)
  have hi₂ := h₂.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _) (μ := haar)
  simp only [f,integral_const_mul,integral_sub hi₁ (hi₂.const_mul r)] at h0
  exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (by positivity))

/-- Display (13), with the real Laplacian on ℂ and normalized angular Haar measure. -/
theorem laplacian_identity {R : ℝ} (hR : R ∈ Ioo 0 1) :
    (∫ r in (0:ℝ)..R, (∫ x, Laplacian.laplacian g (point r x) ∂haar) * (Real.log (R/r)*r)) =
      (∫ x, g (point R x) ∂haar) - g 0 := by
  have hdom {r : ℝ} (hr : r ∈ Icc 0 R) : r ∈ domain := ⟨by linarith [hr.1],hr.2.trans_lt hR.2⟩
  have h₁ : Joint domain (gField g) := fun _ hr x => (g_joint hg hr x).1
  have h₂ : Joint domain (gVel g) := fun _ hr x => (g_joint hg hr x).2.1
  have h₃ : Joint domain (gFlux g) := fun _ hr x => (g_joint hg hr x).2.2.1
  have h₄ : Joint domain (gLap g) := fun _ hr x => (g_joint hg hr x).2.2.2
  have hc (f : ℝ → Torus → ℝ) (H : Joint domain f) :
      ContinuousOn (fun r => ∫ x, f r x ∂haar) (Icc 0 R) :=
    fun _ hr => (mean_cont isOpen_Ioo H (hdom hr)).continuousWithinAt
  have hflux (r : ℝ) (hr : r ∈ Ioo 0 R) : HasDerivAt (fun t => t*∫ x, gVel g t x ∂haar)
      (r*∫ x, gLap g r x ∂haar) r := by
    have hrad := hdom (Ioo_subset_Icc_self hr)
    have hd := mean_deriv (f := fun t x => t*gVel g t x) isOpen_Ioo
      (fun y hy x => continuousAt_fst.mul (h₂ y hy x)) h₃
      (fun y hy x => g_radial_flux hg hy x) hrad
    simpa only [integral_const_mul,g_angular_integral hg hrad] using hd
  have h := Estimates.green_radial hR.1 (hc _ h₁) (hc _ h₂) (hc _ h₄)
    (fun r hr => mean_deriv isOpen_Ioo h₁ h₂ (fun y hy x => g_radial hg hy x)
      (hdom (Ioo_subset_Icc_self hr))) hflux
  simpa only [gField,gLap,point,Complex.ofReal_zero,zero_mul,integral_const,probReal_univ,one_smul] using h

end Holland.Counterexample.Green
