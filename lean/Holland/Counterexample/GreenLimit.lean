-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Holland.Estimates.GreenRadial
public import Holland.Counterexample.BlochConverse
import Mathlib.Tactic

/-! # A finite-radius bound gives an integrable Green density up to radius one -/

@[expose] public noncomputable section

namespace Holland.Counterexample.Green

open MeasureTheory Set Filter
open scoped Topology ENNReal

theorem boundary_bound (K : ℝ → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hc : ∀ R ∈ Ioo (0:ℝ) 1, ContinuousOn K (Icc 0 R))
    (hpos : ∀ r ∈ Ioo (0:ℝ) 1, 0 ≤ K r)
    (hub : ∀ R ∈ Ioo (0:ℝ) 1, (∫ r in (0:ℝ)..R, K r*(Real.log (R/r)*r)) ≤ B) :
    IntervalIntegrable (fun r => K r*(Real.log (1/r)*r)) volume 0 1 ∧
      (∫ r in (0:ℝ)..1, K r*(Real.log (1/r)*r)) ≤ B := by
  let R := BlochConverse.sampleRadius
  have hr (n : ℕ) : R n ∈ Ioo (0:ℝ) 1 :=
    ⟨(by norm_num : (0:ℝ) < 3/4).trans_le (BlochConverse.sample_bounds n).1, (BlochConverse.sample_bounds n).2⟩
  let d (b r : ℝ) := K r*(Real.log (b/r)*r)
  let p (n : ℕ) := (Ioc 0 (R n)).indicator (d (R n))
  let f := (Ioo (0:ℝ) 1).indicator (d 1)
  have hpi (n : ℕ) : Integrable (p n) := by
    apply (integrable_indicator_iff measurableSet_Ioc).2
    apply ContinuousOn.integrableOn_Icc _ |>.mono_set Ioc_subset_Icc_self
    exact (hc _ (hr n)).mul (Estimates.greenWeight_cont (hr n).1).continuousOn
  have hp0 (n : ℕ) (r : ℝ) : 0 ≤ p n r := by
    by_cases ht : r ∈ Ioc 0 (R n)
    · rw [show p n r = d (R n) r from indicator_of_mem ht _]
      exact mul_nonneg (hpos r ⟨ht.1,ht.2.trans_lt (hr n).2⟩)
        (mul_nonneg (Real.log_nonneg ((one_le_div ht.1).2 ht.2)) ht.1.le)
    · rw [show p n r = 0 from indicator_of_notMem ht _]
  have h0 (r : ℝ) : 0 ≤ f r := by
    by_cases ht : r ∈ Ioo (0:ℝ) 1
    · rw [show f r = d 1 r from indicator_of_mem ht _]
      exact mul_nonneg (hpos r ht) (mul_nonneg (Real.log_nonneg ((one_le_div ht.1).2 ht.2.le)) ht.1.le)
    · rw [show f r = 0 from indicator_of_notMem ht _]
  have hlim (r : ℝ) : Tendsto (fun n => p n r) atTop (𝓝 (f r)) := by
    by_cases ht : r ∈ Ioo (0:ℝ) 1
    · rw [show f r = d 1 r from indicator_of_mem ht _]
      have hlog : Tendsto (fun n => Real.log (R n/r)) atTop (𝓝 (Real.log (1/r))) :=
        (Real.continuousAt_log ((div_pos one_pos ht.1).ne' : (1:ℝ)/r ≠ 0)).tendsto.comp (BlochConverse.sample_tendsto.div_const r)
      apply ((hlog.mul_const r).const_mul (K r)).congr'
      filter_upwards [BlochConverse.sample_tendsto.eventually_const_lt ht.2] with n hn
      exact (indicator_of_mem (show r ∈ Ioc 0 (R n) from ⟨ht.1,hn.le⟩) (d (R n))).symm
    · rw [show f r = 0 from indicator_of_notMem ht _]
      apply tendsto_const_nhds.congr
      intro n
      exact (indicator_of_notMem (fun h : r ∈ Ioc 0 (R n) => ht ⟨h.1,h.2.trans_lt (hr n).2⟩) _).symm
  have hle (n : ℕ) : ∫⁻ r, ‖p n r‖ₑ ≤ ENNReal.ofReal B := by
    rw [lintegral_enorm_of_ae_nonneg (Eventually.of_forall (hp0 n)),
      ← ofReal_integral_eq_lintegral_ofReal (hpi n) (Eventually.of_forall (hp0 n)),
      show (∫ r, p n r) = ∫ r in (0:ℝ)..R n, d (R n) r by
        rw [intervalIntegral.integral_of_le (hr n).1.le, ← integral_indicator measurableSet_Ioc]]
    exact ENNReal.ofReal_le_ofReal (hub _ (hr n))
  have hfat : ∫⁻ r, ‖f r‖ₑ ≤ ENNReal.ofReal B :=
    (lintegral_enorm_le_liminf_of_tendsto (Eventually.of_forall hlim) (fun n => (hpi n).aemeasurable.enorm)).trans
      (liminf_le_of_frequently_le' (Frequently.of_forall hle))
  have hfi : Integrable f := ⟨aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hpi n).aestronglyMeasurable)
    (Eventually.of_forall hlim), hasFiniteIntegral_iff_enorm.2 (hfat.trans_lt ENNReal.ofReal_lt_top)⟩
  have hin : IntegrableOn (d 1) (Ioo 0 1) := (integrable_indicator_iff measurableSet_Ioo).1 hfi
  constructor
  · exact (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (0:ℝ) ≤ 1)).2 hin
  · rw [lintegral_enorm_of_ae_nonneg (Eventually.of_forall h0),
      ← ofReal_integral_eq_lintegral_ofReal hfi (Eventually.of_forall h0)] at hfat
    have hInt : (∫ r, f r) ≤ B := (ENNReal.ofReal_le_ofReal_iff hB).mp hfat
    rw [show (∫ r, f r) = ∫ r in Ioo 0 1, d 1 r from integral_indicator measurableSet_Ioo,
      setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)] at hInt
    exact hInt

end Holland.Counterexample.Green
