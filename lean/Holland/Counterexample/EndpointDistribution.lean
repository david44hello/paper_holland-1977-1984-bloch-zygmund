-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Holland.Counterexample.EndpointGrowth
public import Holland.Counterexample.EndpointLevels
import Mathlib.Tactic

/-! # Sublevel masses of the Green energy

For t ≤ R², log(1/t) ≤ 2 log(R/t). Restriction to this interval turns
the entropy bound into a distribution estimate for the logarithmic weight.
-/

@[expose] public noncomputable section

namespace Holland.Counterexample.Endpoint

open MeasureTheory Set Filter Green
open scoped Topology ENNReal

abbrev radialMeasure : Measure ℝ := volume.restrict (Ioo (0:ℝ) 1)
def density (F : ℂ → ℂ) (t : ℝ) := K F t * (Real.log (1/t)*t)
def energyMeasure (F : ℂ → ℂ) : Measure ℝ :=
  radialMeasure.withDensity fun t => ENNReal.ofReal (density F t)
def Y (M t : ℝ) := logScale M (Real.sqrt t)

theorem Y_measurable (M : ℝ) : Measurable (Y M) := by unfold Y logScale; fun_prop

theorem ae_interval (F : ℂ → ℂ) : ∀ᵐ t ∂energyMeasure F, t ∈ Ioo (0:ℝ) 1 :=
  (ae_restrict_mem measurableSet_Ioo).filter_mono (withDensity_absolutelyContinuous _ _).ae_le

theorem Y_lower (F : ℂ → ℂ) {M : ℝ} (hM : 0 < M) : ∀ᵐ t ∂energyMeasure F, 1 ≤ Y M t := by
  filter_upwards [ae_interval F] with t ht
  have hmem : Real.sqrt t ∈ Ico 0 1 := ⟨Real.sqrt_nonneg _,
    by simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt ht.1.le ht.2⟩
  simpa only [Y, ← logScale_zero M] using (logScale_strictMonoOn hM).monotoneOn
    (show (0:ℝ) ∈ Ico 0 1 from ⟨le_rfl, zero_lt_one⟩) hmem (Real.sqrt_nonneg _)

variable {F : ℂ → ℂ} (hF : Bloch F) (hpos : ∀ z ∈ disc, 0 < (F z).re)
variable (h0 : (F 0).re = 1)

include hF hpos in
theorem density_cont {R : ℝ} (hR : R ∈ Ico (0:ℝ) 1) : ContinuousOn (density F) (Icc 0 R) := by
  apply ContinuousOn.mul _ (Estimates.greenWeight_cont one_pos).continuousOn
  intro t ht
  exact (K_cont hF.1 hpos (show t ∈ Green.domain from ⟨by linarith [ht.1],ht.2.trans_lt hR.2⟩)).continuousWithinAt

include hpos in
theorem density_nonnegative {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : 0 ≤ density F t := by
  exact mul_nonneg (K_nonneg hpos (show t ∈ Green.domain from ⟨by linarith [ht.1],ht.2⟩))
    (mul_nonneg (Real.log_nonneg ((one_le_div ht.1).2 ht.2.le)) ht.1.le)

include hF hpos in
theorem density_aemeasurable : AEMeasurable (density F) radialMeasure := by
  apply ContinuousOn.aemeasurable _ measurableSet_Ioo
  intro t ht
  exact ((K_cont hF.1 hpos (show t ∈ Green.domain from ⟨by linarith [ht.1],ht.2⟩)).mul
    (Estimates.greenWeight_cont one_pos).continuousAt).continuousWithinAt

include hF hpos in
theorem energyMass {R : ℝ} (hR : R ∈ Ico (0:ℝ) 1) :
    energyMeasure F (Ioc 0 R) = ENNReal.ofReal (∫ r in (0:ℝ)..R, density F r) := by
  have sub : Ioc (0:ℝ) R ⊆ Ioo (0:ℝ) 1 := fun _ hx => ⟨hx.1,hx.2.trans_lt hR.2⟩
  have hi : IntegrableOn (density F) (Ioc 0 R) :=
    (density_cont hF hpos hR).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [energyMeasure,withDensity_apply _ measurableSet_Ioc,radialMeasure,Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.mpr sub,intervalIntegral.integral_of_le hR.1]
  exact (ofReal_integral_eq_lintegral_ofReal hi
    ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => density_nonnegative hpos (sub ht))).symm

include hF hpos h0 in
theorem square_mass {R : ℝ} (hR : R ∈ Ico (0:ℝ) 1) :
    energyMeasure F (Ioc 0 (R^2)) ≤ ENNReal.ofReal (2*(logScale (blochSemi F) R-1)) := by
  rcases hR.1.eq_or_lt with hzero | hp
  · subst R
    simp
  have hsmall : R^2 ≤ R := by nlinarith [mul_nonneg hp.le (sub_nonneg.mpr hR.2.le)]
  have hs : R^2 ∈ Ico (0:ℝ) 1 := ⟨sq_nonneg _, hsmall.trans_lt hR.2⟩
  rw [energyMass hF hpos hs]
  apply ENNReal.ofReal_le_ofReal
  let J := fun t => K F t*(Real.log (R/t)*t)
  have hKc : ContinuousOn (K F) (Icc 0 R) := fun t ht =>
    (K_cont hF.1 hpos (show t ∈ Green.domain from ⟨by linarith [ht.1],ht.2.trans_lt hR.2⟩)).continuousWithinAt
  have hj : ContinuousOn J (Icc 0 R) := hKc.mul (Estimates.greenWeight_cont hp).continuousOn
  have hJ : IntervalIntegrable J volume 0 R := hj.intervalIntegrable_of_Icc hR.1
  have hd : IntervalIntegrable (density F) volume 0 (R^2) := (density_cont hF hpos hs).intervalIntegrable_of_Icc hs.1
  have hj0 (t : ℝ) (ht : t ∈ Ioc 0 R) : 0 ≤ J t := mul_nonneg
    (K_nonneg hpos (show t ∈ Green.domain from ⟨by linarith [ht.1],ht.2.trans_lt hR.2⟩))
    (mul_nonneg (Real.log_nonneg ((one_le_div ht.1).2 ht.2)) ht.1.le)
  calc
    _ ≤ ∫ t in (0:ℝ)..R^2, 2*J t := by
      apply intervalIntegral.integral_mono_on_of_le_Ioo hs.1 hd ((hJ.mono (by
        rw [uIcc_of_le hs.1,uIcc_of_le hR.1]; exact Icc_subset_Icc le_rfl hsmall) le_rfl).const_mul 2)
      intro t ht
      have hK := K_nonneg hpos (show t ∈ Green.domain from ⟨by linarith [ht.1],ht.2.trans hs.2⟩)
      have he : Real.log t ≤ 2*Real.log R := by
        simpa only [Real.log_pow,Nat.cast_ofNat] using Real.log_le_log ht.1 ht.2.le
      have hlog : Real.log (1/t) ≤ 2*Real.log (R/t) := by
        rw [one_div, Real.log_inv, Real.log_div hp.ne' ht.1.ne']; linarith
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog hK) ht.1.le
      dsimp only [density,J]
      linarith only [this]
    _ = 2*∫ t in (0:ℝ)..R^2, J t := intervalIntegral.integral_const_mul ..
    _ ≤ 2*∫ t in (0:ℝ)..R, J t := by
      gcongr
      exact intervalIntegral.integral_mono_interval le_rfl hs.1 hsmall
        ((ae_restrict_mem measurableSet_Ioc).mono hj0) hJ
    _ ≤ _ := by
      have he := entropy_upper hF hpos h0 ⟨hp,hR.2⟩
      change (∫ t in (0:ℝ)..R, J t) ≤ _ at he
      dsimp only [logScale,radialUpper] at *
      linarith

include hF hpos h0 in
theorem level_mass (hM : 0 < blochSemi F) {y : ℝ} (hy : 1 ≤ y) :
    energyMeasure F {t | Y (blochSemi F) t ≤ y} ≤ ENNReal.ofReal (2*(y-1)) := by
  obtain ⟨R,hr,hyR,hs⟩ := exists_level hM hy
  refine (measure_mono_ae (μ := energyMeasure F) (s := {t | Y (blochSemi F) t ≤ y}) (t := Ioc 0 (R^2)) ?_).trans ?_
  · filter_upwards [ae_interval F] with t ht h using hs ⟨ht,h⟩
  · simpa only [hyR] using square_mass hF hpos h0 hr

end Holland.Counterexample.Endpoint
