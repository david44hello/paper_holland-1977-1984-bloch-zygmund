-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Holland.Counterexample.GreenApplications
public import Holland.Counterexample.HerglotzRepresentation
public import Holland.Estimates.TaylorTrace
import all Holland.Counterexample.GreenAngular
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-! # Radial growth of the positive real part and its entropy -/

@[expose] public noncomputable section

namespace Holland.Counterexample.Endpoint

open MeasureTheory Set Filter Green
open scoped Topology

local instance : IsProbabilityMeasure haar := by unfold haar; infer_instance

def radialUpper (M t : ℝ) := 1 + M/2 * Real.log ((1+t)/(1-t))

theorem upper_deriv (M : ℝ) {t : ℝ} (ht : t ∈ Green.domain) :
    HasDerivAt (radialUpper M) (M/(1-t^2)) t := by
  have hp : 0 < 1+t := by linarith [ht.1]
  have hm : 0 < 1-t := sub_pos.mpr ht.2
  have ha := ((hasDerivAt_id t).const_add 1).log hp.ne'
  have hb := ((hasDerivAt_id t).const_sub 1).log hm.ne'
  have hh := ((ha.sub hb).const_mul (M/2)).const_add 1
  have he : radialUpper M =ᶠ[𝓝 t] (fun x : ℝ => 1+M/2*(Real.log (1+x)-Real.log (1-x))) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
    exact congrArg (fun u : ℝ => 1+M/2*u) (Real.log_div (by linarith [hx.1]) (by linarith [hx.2]))
  apply HasDerivAt.congr_of_eventuallyEq _ he
  convert hh using 1
  · rfl
  · have hprod : 1-t^2 = (1+t)*(1-t) := by ring
    simp only [id_eq,one_mul,neg_one_mul] at *
    rw [hprod]
    field_simp [hm.ne',hp.ne']
    ring

theorem radial_growth {F : ℂ → ℂ} (hF : Bloch F) (h0 : (F 0).re = 1)
    {R : ℝ} (hR : R ∈ Ico 0 1) (x : Torus) :
    u F R x ≤ radialUpper (blochSemi F) R := by
  let M := blochSemi F
  let f := fun t => radialUpper M t - u F t x
  let df := fun t => M/(1-t^2) - (a F t x).re
  have hD {t : ℝ} (ht : t ∈ Icc 0 R) : t ∈ Green.domain := ⟨by linarith [ht.1],ht.2.trans_lt hR.2⟩
  have hd {t : ℝ} (ht : t ∈ Icc 0 R) : HasDerivAt f (df t) t :=
    (upper_deriv M (hD ht)).sub (radial_u hF.1 (hD ht) x)
  have hder {t : ℝ} (ht : t ∈ Icc 0 R) : 0 ≤ df t := by
    have hb := le_csSup hF.2 (mem_image_of_mem (blochWeight F) (point_mem (hD ht) x))
    have hn : ‖point t x‖ = t := by
      simp only [point,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht.1,
        (show ‖fourier 1 x‖ = 1 from Circle.norm_coe _),mul_one]
    change (1-‖point t x‖^2)*‖deriv F (point t x)‖ ≤ M at hb
    rw [hn] at hb
    have hsq : 0 < 1-t^2 := by nlinarith [mul_pos (sub_pos.mpr (ht.2.trans_lt hR.2)) (show 0 < 1+t by linarith [ht.1])]
    apply sub_nonneg.mpr
    refine (Complex.re_le_norm (a F t x)).trans ?_
    rw [a,norm_mul,(show ‖fourier 1 x‖ = 1 from Circle.norm_coe _),mul_one,le_div_iff₀ hsq]
    linarith
  have mono : MonotoneOn f (Icc 0 R) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc ..) (fun t ht => (hd ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd (interior_subset ht)).hasDerivWithinAt) fun t ht => hder (interior_subset ht)
  have he := mono (left_mem_Icc.mpr hR.1) (right_mem_Icc.mpr hR.1) hR.1
  change radialUpper M 0 - u F 0 x ≤ radialUpper M R - u F R x at he
  simp only [radialUpper,u,point,Complex.ofReal_zero,zero_mul,h0,add_zero,sub_zero,div_one,
    Real.log_one,mul_zero,sub_self] at he
  exact sub_nonneg.mp he

def K (F : ℂ → ℂ) (r : ℝ) := ∫ x : Torus, ‖deriv F (point r x)‖^2 / u F r x ∂haar

theorem K_nonneg {F : ℂ → ℂ} (hpos : ∀ z ∈ disc, 0 < (F z).re) {r : ℝ} (hr : r ∈ Green.domain) :
    0 ≤ K F r := integral_nonneg fun x => div_nonneg (sq_nonneg _) (hpos _ (point_mem hr x)).le

theorem K_cont {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F disc) (hpos : ∀ z ∈ disc, 0 < (F z).re)
    {r : ℝ} (hr : r ∈ Green.domain) : ContinuousAt (K F) r := by
  have he : K F = (fun r => ∫ x, energy F entropyPotential r x ∂haar) := by
    funext t
    simp only [K,energy,entropyPotential,div_eq_mul_inv,mul_comm (u F t _)⁻¹]
  rw [he]
  exact mean_cont isOpen_Ioo (fun y hy x => (continuous_fields hF hpos entropyPotential hy x).2.2.2) hr

theorem entropy_upper {F : ℂ → ℂ} (hF : Bloch F) (hpos : ∀ z ∈ disc, 0 < (F z).re)
    (h0 : (F 0).re = 1) {R : ℝ} (hR : R ∈ Ioo 0 1) :
    (∫ r in (0:ℝ)..R, K F r*(Real.log (R/r)*r)) ≤ Real.log (radialUpper (blochSemi F) R) := by
  let M := blochSemi F
  have hd : R ∈ Green.domain := ⟨by linarith [hR.1], hR.2⟩
  have hu : Continuous (u F R) := Complex.continuous_re.comp
    (hF.1.continuousOn.comp_continuous (continuous_const.mul (fourier 1).continuous) (point_mem hd))
  have hp (x : Torus) : 0 < u F R x := hpos _ (point_mem hd x)
  have hj : Continuous (fun x => u F R x * Real.log (u F R x)) := hu.mul (hu.log fun x => (hp x).ne')
  have hi := hu.integrable_of_hasCompactSupport (.of_compactSpace _) (μ := haar)
  rw [show (∫ r in (0:ℝ)..R, K F r*(Real.log (R/r)*r)) = _ from entropy_finite hF.1 hpos h0 hR]
  calc
    _ ≤ ∫ x, u F R x * Real.log (radialUpper M R) ∂haar :=
      integral_mono (hj.integrable_of_hasCompactSupport (.of_compactSpace _)) (hi.mul_const _)
        (fun x => mul_le_mul_of_nonneg_left
          (Real.log_le_log (hp x) (radial_growth hF h0 ⟨hR.1.le,hR.2⟩ x)) (hp x).le)
    _ = _ := by
      rw [integral_mul_const]
      have hm : (∫ x, u F R x ∂haar) = (F 0).re :=
        Estimates.realpart_mean hF.1 (HerglotzRepresentation.taylor_of_holomorphic F hF.1) ⟨hR.1.le,hR.2⟩
      rw [hm,h0,one_mul]

end Holland.Counterexample.Endpoint
