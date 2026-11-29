-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Holland.Counterexample.EndpointDistribution
public import Holland.Counterexample.EndpointLayer
public import Holland.Estimates.CubicIntegration
import Mathlib.Tactic

/-! # The strict weighted Green energy estimate at the cubic endpoint (16) -/

@[expose] public noncomputable section

namespace Holland.Counterexample.Endpoint

open MeasureTheory Set Filter Green
open scoped Topology ENNReal

/-- The normalized Green density is integrable with endpoint weight. Subtracting
one in the sublevel estimate improves the paper's upper bound to 2/ε. -/
theorem weighted_energy_le {F : ℂ → ℂ} (hf : Bloch F) (hpos : ∀ z ∈ disc, 0 < (F z).re)
    (h0 : (F 0).re = 1) (hM : 0 < blochSemi F) {ε : ℝ} (hε : 0 < ε) :
    IntervalIntegrable (Estimates.weightedGreen F (blochSemi F) (1+ε)) volume 0 1 ∧
      (∫ r in (0:ℝ)..1, Estimates.weightedGreen F (blochSemi F) (1+ε) r) ≤ 2/ε := by
  let M := blochSemi F
  let w := fun r => 1/(Y M r)^(1+ε)
  have hsub (y : ℝ) (hy : 1 ≤ y) := level_mass hf hpos h0 hM hy
  obtain ⟨hwi,hwb⟩ := EndpointLayer.integrable_and_integral_le (Y_measurable M) (Y_lower F hM) hsub hε
  change Integrable w (energyMeasure F) at hwi
  change (∫ r, w r ∂energyMeasure F) ≤ 2/ε at hwb
  let f := fun r => ENNReal.ofReal (density F r)
  have hm : AEMeasurable f radialMeasure := ENNReal.measurable_ofReal.comp_aemeasurable (density_aemeasurable hf hpos)
  have ht : ∀ᵐ r ∂radialMeasure, f r < ∞ := Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have he : (fun r => (f r).toReal • w r) =ᵐ[radialMeasure] Estimates.weightedGreen F M (1+ε) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    rw [show (f r).toReal = density F r from ENNReal.toReal_ofReal (density_nonnegative hpos hr), smul_eq_mul]
    simp only [density,K,point,u,w,Y,logScale,Estimates.weightedGreen,Estimates.diskEnergyDensity,
      Estimates.radiusLog,show (2:ℝ)-1 = 1 by norm_num,Real.rpow_one,one_div,div_eq_mul_inv]
    ring
  have hi := (integrable_withDensity_iff_integrable_smul₀' hm ht).mp hwi
  have hi' : IntegrableOn (Estimates.weightedGreen F M (1+ε)) (Ioo 0 1) := hi.congr he
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 hi',?_⟩
  rw [energyMeasure,integral_withDensity_eq_integral_toReal_smul₀ hm ht,integral_congr_ae he] at hwb
  change (∫ r in Ioo (0:ℝ) 1, Estimates.weightedGreen F M (1+ε) r) ≤ 2/ε at hwb
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one] at hwb
  exact hwb

theorem weighted_energy {F : ℂ → ℂ} (hf : Bloch F) (hpos : ∀ z ∈ disc, 0 < (F z).re)
    (h0 : (F 0).re = 1) (hM : 0 < blochSemi F) {ε : ℝ} (hε : 0 < ε) :
    IntervalIntegrable (Estimates.weightedGreen F (blochSemi F) (1+ε)) volume 0 1 ∧
      (∫ r in (0:ℝ)..1, Estimates.weightedGreen F (blochSemi F) (1+ε) r) < 2*(1+ε)/ε := by
  obtain ⟨hi,hb⟩ := weighted_energy_le hf hpos h0 hM hε
  exact ⟨hi, hb.trans_lt ((div_lt_div_iff_of_pos_right hε).2 (by linarith))⟩

end Holland.Counterexample.Endpoint
