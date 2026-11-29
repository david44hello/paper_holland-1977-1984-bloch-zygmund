-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Holland.Counterexample.GreenIdentity
public import Holland.Counterexample.GreenLimit
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic

/-! # The power and entropy Green--Hardy--Stein identities (Lemma 4.1) -/

@[expose] public noncomputable section

namespace Holland.Counterexample.Green

open MeasureTheory Set Filter
open scoped Topology Real

local instance : IsProbabilityMeasure haar := by unfold haar; infer_instance

def powerPotential (a : ℝ) : Potential where
  val y := -(y^a)
  first y := -a*y^(a-1)
  second y := a*(1-a)*y^(a-2)
  dval y hy := by simpa only [Pi.neg_def,neg_mul] using (Real.hasDerivAt_rpow_const (p := a) (Or.inl hy.ne')).neg
  dfirst y hy := by
    convert (Real.hasDerivAt_rpow_const (p := a-1) (Or.inl hy.ne')).const_mul (-a) using 1
    ring_nf
  continuous_second y hy := continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (Or.inl hy.ne'))

def entropyPotential : Potential where
  val y := y*Real.log y
  first y := Real.log y+1
  second y := y⁻¹
  dval y hy := Real.hasDerivAt_mul_log hy.ne'
  dfirst y hy := by simpa only [one_div] using (Real.hasDerivAt_log hy.ne').add_const 1
  continuous_second y hy := continuousAt_inv₀ hy.ne'

def energyMean (F : ℂ → ℂ) (α r : ℝ) :=
  ∫ x : Torus, ‖deriv F (point r x)‖^2 / (u F r x)^(2-α) ∂haar

variable {F : ℂ → ℂ} (hf : DifferentiableOn ℂ F disc)
variable (hpos : ∀ z ∈ disc, 0 < (F z).re) (h0 : (F 0).re = 1)

include hpos in
theorem power_energy {r : ℝ} (hr : r ∈ domain) (α : ℝ) :
    (∫ x, energy F (powerPotential α) r x ∂haar) = α*(1-α)*energyMean F α r := by
  rw [energyMean, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  have hx : 0 < u F r x := hpos _ (point_mem hr x)
  simp only [energy,powerPotential,div_eq_mul_inv]
  rw [show α-2 = -(2-α) by ring, Real.rpow_neg hx.le]
  ring

include hf hpos h0

theorem alpha_finite {α R : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) (hR : R ∈ Ioo (0:ℝ) 1) :
    α*(1-α)*(∫ r in (0:ℝ)..R, energyMean F α r * (Real.log (R/r)*r)) =
      1 - (∫ x, (u F R x)^α ∂haar) ∧ 1 - (∫ x, (u F R x)^α ∂haar) < 1 := by
  have he := potential_identity hf hpos (powerPotential α) hR
  have eqn : (∫ r in (0:ℝ)..R, (∫ x, energy F (powerPotential α) r x ∂haar)*(Real.log (R/r)*r)) =
      α*(1-α)*(∫ r in (0:ℝ)..R, energyMean F α r * (Real.log (R/r)*r)) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le hR.1.le] at hr
    dsimp only
    rw [power_energy hpos (show r ∈ domain from ⟨by linarith [hr.1],hr.2.trans_lt hR.2⟩)]
    ring
  have hRu : R ∈ domain := ⟨by linarith [hR.1],hR.2⟩
  have hc : Continuous (fun x => (u F R x)^α) := by
    apply Continuous.rpow_const
    · exact Complex.continuous_re.comp (hf.continuousOn.comp_continuous
        (continuous_const.mul (fourier 1).continuous) (point_mem hRu))
    · intro x
      exact Or.inl (hpos _ (point_mem hRu x)).ne'
  have hx (x : Torus) : 0 < (u F R x)^α := Real.rpow_pos_of_pos (hpos _ (point_mem hRu x)) _
  have hi : 0 < (∫ x, (u F R x)^α ∂haar) := by
    apply (integral_pos_iff_support_of_nonneg (fun x => (hx x).le)
      (hc.integrable_of_hasCompactSupport (.of_compactSpace _))).2
    have huniv : Function.support (fun x => (u F R x)^α) = univ := Set.eq_univ_of_forall fun x => (hx x).ne'
    rw [huniv,measure_univ]
    norm_num
  rw [eqn] at he
  simp only [powerPotential,h0,Real.one_rpow,integral_neg] at he
  exact ⟨by linarith,by linarith⟩

theorem entropy_finite {R : ℝ} (hR : R ∈ Ioo (0:ℝ) 1) :
    (∫ r in (0:ℝ)..R, (∫ x, ‖deriv F (point r x)‖^2 / u F r x ∂haar) * (Real.log (R/r)*r)) =
      ∫ x, u F R x * Real.log (u F R x) ∂haar := by
  have ht := potential_identity hf hpos entropyPotential hR
  simpa only [energy,entropyPotential,div_eq_mul_inv,h0,Real.log_one,mul_zero,sub_zero,
    mul_comm (u F _ _)⁻¹] using ht

theorem alpha_global {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) :
    IntervalIntegrable (fun r => energyMean F α r * (Real.log (1/r)*r)) volume 0 1 ∧
      (∫ r in (0:ℝ)..1, energyMean F α r * (Real.log (1/r)*r)) ≤ 1/(α*(1-α)) := by
  have ha : 0 < α*(1-α) := mul_pos hα.1 (sub_pos.mpr hα.2)
  apply boundary_bound (energyMean F α) (by positivity)
  · intro R hR r hr
    have hd : r ∈ domain := ⟨by linarith [hr.1], hr.2.trans_lt hR.2⟩
    have hc := mean_cont isOpen_Ioo (fun y hy x => (continuous_fields hf hpos (powerPotential α) hy x).2.2.2) hd
    have hs : (fun y => (∫ x, energy F (powerPotential α) y x ∂haar)/(α*(1-α))) =ᶠ[𝓝 r] energyMean F α := by
      filter_upwards [isOpen_Ioo.mem_nhds hd] with y hy
      rw [power_energy hpos hy]
      exact mul_div_cancel_left₀ _ ha.ne'
    exact (hc.div_const _).congr_of_eventuallyEq hs.symm |>.continuousWithinAt
  · intro r hr
    apply integral_nonneg
    intro x
    apply div_nonneg (sq_nonneg _) (Real.rpow_nonneg _ _)
    exact (hpos _ (point_mem (show r ∈ domain from ⟨by linarith [hr.1],hr.2⟩) x)).le
  · intro R hR
    obtain ⟨he,hs⟩ := alpha_finite hf hpos h0 hα hR
    rw [le_div_iff₀ ha]
    linarith

end Holland.Counterexample.Green
