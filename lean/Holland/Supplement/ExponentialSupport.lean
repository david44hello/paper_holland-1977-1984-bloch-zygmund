-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Holland.Supplement.ExponentialWindow
public import Holland.Counterexample.Localization
import all Holland.Supplement.ExponentialWindow
import all Holland.Counterexample.Localization
import all Holland.Counterexample.SignedPrimitive
import Mathlib.Tactic

/-! # Physical support of the actual exponential autocorrelation -/

@[expose] public noncomputable section

namespace Holland.Supplement.ExponentialWindow

open MeasureTheory Set Filter Holland.Counterexample Holland.Counterexample.SignedDyadic
open scoped Topology Real ENNReal

def window (d : ℝ) (x : Torus) : ℝ := ∫ t, mask d t * mask d (t-x) ∂m

theorem autocorr_eq (d : ℝ) (x : Torus) : autocorr d x = (window d x : ℂ) := integral_complex_ofReal

theorem window_nonneg (d : ℝ) (x : Torus) : 0 ≤ window d x := by
  apply integral_nonneg
  intro t
  have h (v : Torus) : 0 ≤ mask d v := by unfold mask; split <;> positivity
  exact mul_nonneg (h _) (h _)

theorem window_neg (d : ℝ) (x : Torus) : window d (-x) = window d x := by
  unfold window
  rw [← integral_add_right_eq_self (μ := m) (fun t : Torus => mask d t * mask d (t-x)) x]
  simp only [sub_neg_eq_add,add_sub_cancel_right]
  apply integral_congr_ae
  exact Eventually.of_forall fun t => mul_comm _ _

private theorem continuousAt_mask {d : ℝ} {y : Torus} (h0 : y ≠ 0) (hd : y ≠ (d:Torus)) :
    ContinuousAt (mask d) y := by
  have hc : ContinuousAt rep y := continuous_subtype_val.continuousAt.comp
    (AddCircle.continuousAt_equivIco 1 0 (by simpa using h0))
  have hn : rep y ≠ d := fun h => hd ((coe_rep y).symm.trans (congrArg ((↑) : ℝ → Torus) h))
  rcases lt_or_gt_of_ne hn with hl | hl
  · apply ((Real.continuous_exp.continuousAt.comp (hc.neg.div_const d))).congr_of_eventuallyEq
    filter_upwards [hc.tendsto.eventually_lt_const hl] with z hz
    exact ite_eq_left hz.le
  · apply (continuousAt_const (y := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [hc.tendsto.eventually_const_lt hl] with z hz
    exact ite_eq_right hz.not_ge

theorem window_continuous {d : ℝ} (hd : 0 < d) : Continuous (window d) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply continuousAt_of_dominated (F := fun y t => mask d t * mask d (t-y)) (bound := fun _ => (1:ℝ))
  · exact Eventually.of_forall fun y => ((measurable_mask d).mul
      ((measurable_mask d).comp (measurable_id.sub measurable_const))).aestronglyMeasurable
  · exact Eventually.of_forall fun y => Eventually.of_forall fun t => by
      simp only [Real.norm_eq_abs,abs_mul]
      exact mul_le_one₀ (mask_bound hd _) (abs_nonneg _) (mask_bound hd _)
  · exact integrable_const _
  · filter_upwards [m.ae_ne x,m.ae_ne ((d:Torus)+x)] with t ht ht'
    have houter := continuousAt_mask (d := d) (sub_ne_zero.mpr ht)
      (fun h => ht' (sub_eq_iff_eq_add.mp h))
    exact continuousAt_const.mul (houter.comp (f := fun y : Torus => t-y) (continuousAt_const.sub continuousAt_id))

/-- On the positive half of the fundamental interval, only u<t<d contributes.
The integration set is empty when u≥d, including the endpoint u=d. -/
theorem overlap {d u : ℝ} (hd : 0 < d) (hd' : d < 1/2)
    (hu : u ∈ Icc (0:ℝ) (1/2)) :
    window d (u:Torus) = ∫ t in Ioo u d, Real.exp (-t/d)*Real.exp (-(t-u)/d) := by
  let g := fun t : ℝ => Real.exp (-t/d)*Real.exp (-(t-u)/d)
  let f := fun t : Torus => mask d t * mask d (t-(u:Torus))
  have hv : (volume : Measure Torus) = m := by simp [AddCircle.volume_eq_smul_haarAddCircle]
  have h := AddCircle.intervalIntegral_preimage 1 0 f
  rw [zero_add,intervalIntegral.integral_of_le zero_le_one,hv] at h
  change (∫ t, f t ∂m) = _
  rw [← h, ← setIntegral_congr_set (Ioo_ae_eq_Ioc : Ioo (0:ℝ) 1 =ᵐ[volume] Ioc 0 1)]
  have he : (fun t : ℝ => f (t:Torus)) =ᵐ[volume.restrict (Ioo 0 1)] (Ioo u d).indicator g := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo,ae_restrict_of_ae (volume.ae_ne u),
      ae_restrict_of_ae (volume.ae_ne d)] with t ht htu htd
    have ht0 : rep (t:Torus) = t := (rep_coe _).trans (Int.fract_eq_self.mpr ⟨ht.1.le,ht.2⟩)
    have hu0 : rep (u:Torus) = u := (rep_coe _).trans (Int.fract_eq_self.mpr ⟨hu.1,by linarith [hu.2]⟩)
    by_cases htd' : t < d
    · by_cases hut : u < t
      · rw [indicator_of_mem (show t ∈ Ioo u d from ⟨hut,htd'⟩)]
        simp only [f,g,mask,rep_sub,ht0,hu0,ite_eq_left hut.le,ite_eq_left htd'.le,
          ite_eq_left (show t-u ≤ d by linarith [hu.1])]
      · rw [indicator_of_notMem (show t ∉ Ioo u d from fun h => hut h.1)]
        have htu' : ¬ u ≤ t := fun h => hut (lt_of_le_of_ne h htu.symm)
        simp only [f,mask,rep_sub,ht0,hu0,ite_eq_right htu',
          ite_eq_right (show ¬ t-u+1 ≤ d by linarith [hu.2,ht.1]),mul_zero]
    · rw [indicator_of_notMem (show t ∉ Ioo u d from fun h => htd' h.2)]
      simp only [f,mask,ht0,ite_eq_right (show ¬ t ≤ d from fun h => htd' (lt_of_le_of_ne h htd)),zero_mul]
  rw [integral_congr_ae he,integral_indicator measurableSet_Ioo,
    Measure.restrict_restrict measurableSet_Ioo,inter_eq_left.mpr (show Ioo u d ⊆ Ioo (0:ℝ) 1 from
      fun t h => ⟨hu.1.trans_lt h.1, h.2.trans (by linarith)⟩)]

theorem window_pos_iff {d : ℝ} (hd : 0 < d) (hd' : d < 1/2) (x : Torus) :
    0 < window d x ↔ ‖x‖ < d := by
  have hp (u : ℝ) (hu : u ∈ Icc (0:ℝ) (1/2)) : 0 < window d (u:Torus) ↔ u < d := by
    rw [overlap hd hd' hu]
    by_cases h : u < d
    · refine iff_of_true ?_ h
      let g := fun t : ℝ => Real.exp (-t/d)*Real.exp (-(t-u)/d)
      have hc : Continuous g := by dsimp [g]; fun_prop
      have hi : IntegrableOn g (Ioo u d) := hc.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
      apply (integral_pos_iff_support_of_nonneg (fun t => by dsimp [g]; positivity) hi).2
      have hf : Function.support g = univ := eq_univ_of_forall fun t => (mul_pos (Real.exp_pos _) (Real.exp_pos _)).ne'
      rw [hf,Measure.restrict_apply_univ,Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (sub_pos.mpr h)
    · simp [Ioo_eq_empty_of_le (le_of_not_gt h),h]
  let a := (AddCircle.equivIco 1 (-(1/2):ℝ) x).val
  have hrep : (a:Torus) = x := AddCircle.coe_equivIco
  have ha : |a| ≤ 1/2 := abs_le.mpr ⟨(AddCircle.equivIco 1 (-(1/2):ℝ) x).property.1,
    by have := (AddCircle.equivIco 1 (-(1/2):ℝ) x).property.2; dsimp [a]; linarith⟩
  rw [← hrep, Localization.coe_norm ha]
  rcases le_total 0 a with h | h
  · rw [abs_of_nonneg h] at ha ⊢
    exact hp a ⟨h,ha⟩
  · rw [abs_of_nonpos h] at ha ⊢
    simpa only [AddCircle.coe_neg,window_neg] using hp (-a) ⟨neg_nonneg.mpr h,ha⟩

theorem support_window_eq_tent {d : ℝ} (hd : 0 < d) (hd' : d < 1/2) :
    Function.support (window d) = Function.support (Localization.window d) := by
  ext x
  change window d x ≠ 0 ↔ (max (d-‖x‖) 0)^2 ≠ 0
  rw [← (window_nonneg d x).lt_iff_ne',window_pos_iff hd hd']
  constructor
  · intro h
    exact pow_ne_zero _ (ne_of_gt (lt_max_of_lt_left (sub_pos.mpr h)))
  · intro h
    by_contra! hn
    exact h (by rw [max_eq_right (sub_nonpos.mpr hn)]; norm_num)

theorem tsupport_window {d : ℝ} (hd : 0 < d) (hd' : d < 1/2) :
    tsupport (window d) = Localization.arc d := by
  rw [tsupport, support_window_eq_tent hd hd', Localization.window_support hd']
  let f : ℝ → Torus := (↑)
  have hf : Continuous f := AddCircle.continuous_mk' 1
  change closure (f '' Ioo (-d) d) = f '' Icc (-d) d
  refine le_antisymm (closure_minimal (image_mono Ioo_subset_Icc_self) (isCompact_Icc.image hf).isClosed) ?_
  rw [← closure_Ioo (show -d ≠ d by linarith)]
  exact image_closure_subset_closure_image hf

end Holland.Supplement.ExponentialWindow
