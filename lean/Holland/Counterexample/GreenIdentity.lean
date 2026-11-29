-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Holland.Counterexample.GreenAngular
import Mathlib.Tactic

/-! # The finite-radius Green identity for a potential of the real part -/

@[expose] public noncomputable section

namespace Holland.Counterexample.Green

open MeasureTheory Set Filter
open scoped Topology Real

local instance : IsProbabilityMeasure haar := by unfold haar; infer_instance

private theorem angular_integral {F : ℂ → ℂ} (hf : DifferentiableOn ℂ F disc)
    (hpos : ∀ z ∈ disc, 0 < (F z).re) (V : Potential) {r : ℝ} (hr : r ∈ domain) :
    ∫ x, fluxDer F V r x ∂haar = r * ∫ x, energy F V r x ∂haar := by
  let f := fun x => (2*π)*(fluxDer F V r x - r*energy F V r x)
  have hc₁ : Continuous (fluxDer F V r) := slice (fun y hy x => (continuous_fields hf hpos V hy x).2.2.1) hr
  have hc₂ : Continuous (energy F V r) := slice (fun y hy x => (continuous_fields hf hpos V hy x).2.2.2) hr
  have hc : Continuous f := continuous_const.mul (hc₁.sub (continuous_const.mul hc₂))
  have hder (t : ℝ) : HasDerivAt (fun y : ℝ => current F V r (y:Torus)) (f (t:Torus)) t :=
    angular_current hf hpos V hr t
  have tip : ((1:ℝ) : Torus) = 0 := by exact AddCircle.coe_period (1:ℝ)
  have hpi : ∫ t in (0:ℝ)..1, f (t:Torus) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hder t)
      ((hc.comp (AddCircle.continuous_mk' (p := (1:ℝ)))).intervalIntegrable _ _),tip,AddCircle.coe_zero,sub_self]
  have hvol : haar = (volume : Measure Torus) := by
    simpa [haar] using (AddCircle.volume_eq_smul_haarAddCircle (T := (1:ℝ))).symm
  have h0 : (∫ x, f x ∂haar) = 0 := by
    rw [hvol, ← AddCircle.intervalIntegral_preimage 1 0 f, zero_add]
    exact hpi
  have hi₁ := hc₁.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _) (μ := haar)
  have hi₂ := hc₂.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _) (μ := haar)
  simp only [f, integral_const_mul, integral_sub hi₁ (hi₂.const_mul r)] at h0
  exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (by positivity))

theorem potential_identity {F : ℂ → ℂ} (hf : DifferentiableOn ℂ F disc)
    (hpos : ∀ z ∈ disc, 0 < (F z).re) (V : Potential) {R : ℝ} (hR : R ∈ Ioo 0 1) :
    (∫ r in (0:ℝ)..R, (∫ x, energy F V r x ∂haar) * (Real.log (R/r)*r)) =
      (∫ x, V.val (u F R x) ∂haar) - V.val (F 0).re := by
  have hdom {r : ℝ} (hr : r ∈ Icc 0 R) : r ∈ domain := ⟨by linarith [hr.1],hr.2.trans_lt hR.2⟩
  have h₁ : Joint domain (field F V) := fun r hr x => (continuous_fields hf hpos V hr x).1
  have h₂ : Joint domain (velocity F V) := fun r hr x => (continuous_fields hf hpos V hr x).2.1
  have h₃ : Joint domain (fluxDer F V) := fun r hr x => (continuous_fields hf hpos V hr x).2.2.1
  have h₄ : Joint domain (energy F V) := fun r hr x => (continuous_fields hf hpos V hr x).2.2.2
  have hc (f : ℝ → Torus → ℝ) (H : Joint domain f) :
      ContinuousOn (fun r => ∫ x, f r x ∂haar) (Icc 0 R) :=
    fun r hr => (mean_cont isOpen_Ioo H (hdom hr)).continuousWithinAt
  have hflux (r : ℝ) (hr : r ∈ Ioo 0 R) : HasDerivAt (fun t => t* ∫ x, velocity F V t x ∂haar)
      (r*(∫ x, energy F V r x ∂haar)) r := by
    have hrad := hdom (Ioo_subset_Icc_self hr)
    have hd := mean_deriv (f := fun t x => t*velocity F V t x) isOpen_Ioo
      (fun y hy x => continuousAt_fst.mul (h₂ y hy x)) h₃
      (fun y hy x => radial_flux hf hpos V hy x) hrad
    simpa only [integral_const_mul,angular_integral hf hpos V hrad] using hd
  have h := Estimates.green_radial hR.1 (hc _ h₁) (hc _ h₂) (hc _ h₄)
    (fun r hr => mean_deriv isOpen_Ioo h₁ h₂ (fun y hy x => radial_field hf hpos V hy x)
      (hdom (Ioo_subset_Icc_self hr))) hflux
  simpa only [field,u,point,Complex.ofReal_zero,zero_mul,integral_const,probReal_univ,one_smul] using h

end Holland.Counterexample.Green
