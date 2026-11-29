-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Holland.Counterexample.GreenMeans
public import Holland.Estimates.GreenRadial
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic

/-! # The angular current for Green's formula on a holomorphic real part -/

@[expose] public noncomputable section

namespace Holland.Counterexample.Green

open MeasureTheory Set Filter Complex
open scoped Topology Real

local instance : IsProbabilityMeasure haar := by unfold haar; infer_instance

structure Potential where
  val : ℝ → ℝ
  first : ℝ → ℝ
  second : ℝ → ℝ
  dval : ∀ y, 0 < y → HasDerivAt val (first y) y
  dfirst : ∀ y, 0 < y → HasDerivAt first (second y) y
  continuous_second : ∀ y, 0 < y → ContinuousAt second y

abbrev domain := Ioo (-1:ℝ) 1
def point (r : ℝ) (x : Torus) : ℂ := (r:ℂ) * fourier 1 x
def u (F : ℂ → ℂ) (r : ℝ) (x : Torus) := (F (point r x)).re
def a (F : ℂ → ℂ) (r : ℝ) (x : Torus) := deriv F (point r x) * fourier 1 x
def b (F : ℂ → ℂ) (r : ℝ) (x : Torus) := deriv (deriv F) (point r x) * (fourier 1 x)^2

def field (F : ℂ → ℂ) (V : Potential) (r : ℝ) (x : Torus) := V.val (u F r x)
def velocity (F : ℂ → ℂ) (V : Potential) (r : ℝ) (x : Torus) := V.first (u F r x) * (a F r x).re
def energy (F : ℂ → ℂ) (V : Potential) (r : ℝ) (x : Torus) := V.second (u F r x) * ‖deriv F (point r x)‖^2
def fluxDer (F : ℂ → ℂ) (V : Potential) (r : ℝ) (x : Torus) :=
  velocity F V r x + r*(V.second (u F r x)*(a F r x).re^2 + V.first (u F r x) * (b F r x).re)
def current (F : ℂ → ℂ) (V : Potential) (r : ℝ) (x : Torus) := V.first (u F r x) * (a F r x).im

theorem point_mem {r : ℝ} (hr : r ∈ domain) (x : Torus) : point r x ∈ disc := by
  change -1 < r ∧ r < 1 at hr
  simpa only [point,disc,Metric.mem_ball,dist_zero_right,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    (show ‖fourier 1 x‖ = 1 from Circle.norm_coe _),mul_one,abs_lt] using hr

private theorem radial_point (r : ℝ) (x : Torus) : HasDerivAt (fun y => point y x) (fourier 1 x) r := by
  simpa [point] using (Complex.ofRealCLM.hasDerivAt (x := r)).mul_const (fourier 1 x)

variable {F : ℂ → ℂ} (hf : DifferentiableOn ℂ F disc) (hpos : ∀ z ∈ disc, 0 < (F z).re)
variable (V : Potential)

include hf

private theorem d1 {z : ℂ} (hz : z ∈ disc) : HasDerivAt F (deriv F z) z :=
  ((hf z hz).differentiableAt (Metric.isOpen_ball.mem_nhds hz)).hasDerivAt

private theorem d2 {z : ℂ} (hz : z ∈ disc) : HasDerivAt (deriv F) (deriv (deriv F) z) z :=
  ((hf.analyticOnNhd Metric.isOpen_ball).deriv z hz).differentiableAt.hasDerivAt

private theorem radial_u {r : ℝ} (hr : r ∈ domain) (x : Torus) :
    HasDerivAt (fun y => u F y x) (a F r x).re r := by
  have h := (d1 hf (point_mem hr x)).scomp r (radial_point r x)
  simpa only [u,a,Complex.reCLM_apply,Function.comp_def,smul_eq_mul,mul_comm (fourier 1 x)] using
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt r h

private theorem radial_a {r : ℝ} (hr : r ∈ domain) (x : Torus) :
    HasDerivAt (fun y => (a F y x).re) (b F r x).re r := by
  have h := ((d2 hf (point_mem hr x)).scomp r (radial_point r x)).mul_const (fourier 1 x)
  have he : (fourier 1 x • deriv (deriv F) (point r x)) * fourier 1 x = b F r x := by
    simp only [smul_eq_mul,b]; ring
  rw [he] at h
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt r h

include hpos

theorem radial_field {r : ℝ} (hr : r ∈ domain) (x : Torus) :
    HasDerivAt (fun y => field F V y x) (velocity F V r x) r :=
  (V.dval _ (hpos _ (point_mem hr x))).comp r (radial_u hf hr x)

theorem radial_flux {r : ℝ} (hr : r ∈ domain) (x : Torus) :
    HasDerivAt (fun y => y*velocity F V y x) (fluxDer F V r x) r := by
  have hu := radial_u hf hr x
  have ha := radial_a hf hr x
  have hv := ((V.dfirst _ (hpos _ (point_mem hr x))).comp r hu).mul ha
  convert (hasDerivAt_id r).mul hv using 1
  · rfl
  · simp only [id_eq,fluxDer,velocity,u,Pi.mul_apply,Function.comp_apply]; ring

theorem continuous_fields {r : ℝ} (hr : r ∈ domain) (x : Torus) :
    ContinuousAt (field F V).uncurry (r,x) ∧ ContinuousAt (velocity F V).uncurry (r,x) ∧
    ContinuousAt (fluxDer F V).uncurry (r,x) ∧ ContinuousAt (energy F V).uncurry (r,x) := by
  have hp : ContinuousAt point.uncurry (r,x) :=
    (Complex.continuous_ofReal.continuousAt.comp continuousAt_fst).mul ((fourier 1).continuous.continuousAt.comp continuousAt_snd)
  have ha := hf.analyticOnNhd Metric.isOpen_ball
  have hz := point_mem hr x
  have hu : ContinuousAt (u F).uncurry (r,x) :=
    Complex.continuous_re.continuousAt.comp ((ha _ hz).continuousAt.comp (f := point.uncurry) hp)
  have hj := (ha.deriv _ hz).continuousAt.comp (f := point.uncurry) hp
  have hjj := (ha.deriv.deriv _ hz).continuousAt.comp (f := point.uncurry) hp
  have hw : ContinuousAt (fun z : ℝ × Torus => fourier 1 z.2) (r,x) :=
    (fourier 1).continuous.continuousAt.comp continuousAt_snd
  have hc : ContinuousAt (a F).uncurry (r,x) := hj.mul hw
  have he : ContinuousAt (b F).uncurry (r,x) := hjj.mul (hw.pow 2)
  have hpos' : 0 < u F r x := hpos _ hz
  have hv := (V.dval _ hpos').continuousAt.comp (f := (u F).uncurry) hu
  have h1 := (V.dfirst _ hpos').continuousAt.comp (f := (u F).uncurry) hu
  have h2 := (V.continuous_second _ hpos').comp (f := (u F).uncurry) hu
  have hvv : ContinuousAt (velocity F V).uncurry (r,x) := h1.mul (Complex.continuous_re.continuousAt.comp hc)
  exact ⟨hv,hvv,hvv.add (continuousAt_fst.mul ((h2.mul ((Complex.continuous_re.continuousAt.comp hc).pow 2)).add
    (h1.mul (Complex.continuous_re.continuousAt.comp he)))),h2.mul (hj.norm.pow 2)⟩

omit hf hpos in
private theorem circle_deriv (t : ℝ) :
    HasDerivAt (fun y : ℝ => fourier 1 (y : Torus)) ((2*π:ℝ)*Complex.I*fourier 1 (t:Torus)) t := by
  let z : ℂ := (2*π:ℝ)*Complex.I
  have he (y : ℝ) : fourier 1 (y:Torus) = Complex.exp (z*y) := by
    rw [fourier_coe_apply]
    simp [z]
  simp only [he]
  have hh := (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul z
  convert (Complex.hasDerivAt_exp _).scomp t hh using 1 <;> simp [Function.comp_def,z,smul_eq_mul] <;> ring

theorem angular_current {r : ℝ} (hr : r ∈ domain) (t : ℝ) :
    HasDerivAt (fun y : ℝ => current F V r (y:Torus))
      ((2*π)*(fluxDer F V r (t:Torus) - r*energy F V r (t:Torus))) t := by
  let x : Torus := t
  let w := fourier 1 x
  let d := deriv F (point r x)
  let dd := deriv (deriv F) (point r x)
  let c : ℂ := (2*π:ℝ)*I
  have hw := circle_deriv t
  have hz := hw.const_mul (r:ℂ)
  have hF := (d1 hf (point_mem hr x)).scomp t hz
  have hD := (d2 hf (point_mem hr x)).scomp t hz
  have hu := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hF
  have ha := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hD.mul hw)
  have hh := ((V.dfirst (u F r x) (hpos _ (point_mem hr x))).comp t hu).mul ha
  have hnorm : w.re^2 + w.im^2 = 1 := by
    have he := Complex.sq_norm_sub_sq_re w
    have hw : ‖w‖ = 1 := Circle.norm_coe _
    rw [hw] at he
    linarith
  have hdNorm : ‖d‖^2 = d.re^2+d.im^2 := by linarith [Complex.sq_norm_sub_sq_re d]
  change HasDerivAt _ _ _
  convert hh using 1
  · rfl
  change (2*π)*(V.first (u F r x)*(d*w).re +
    r*(V.second (u F r x)*(d*w).re^2 + V.first (u F r x)*(dd*w^2).re) -
    r*(V.second (u F r x)*‖d‖^2)) =
    (V.second (u F r x)*((r*(c*w))*d).re)*(d*w).im +
    V.first (u F r x)*(((r*(c*w))*dd)*w + d*(c*w)).im
  rw [hdNorm]
  simp only [c, Complex.mul_re, Complex.mul_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, pow_two, zero_mul, mul_zero, one_mul, mul_one, add_zero, zero_add, sub_zero, zero_sub]
  linear_combination (2*π*r*V.second (u F r x)*(d.re^2+d.im^2)) * hnorm

end Holland.Counterexample.Green
