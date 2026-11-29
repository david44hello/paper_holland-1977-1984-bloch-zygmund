-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Holland.Defs.Basic
public import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic

/-! # Differentiation of smooth circle means on an open radial interval -/

@[expose] public noncomputable section

namespace Holland.Counterexample.Green

open MeasureTheory Set Filter
open scoped Topology

local instance : IsProbabilityMeasure haar := by unfold haar; infer_instance

abbrev Joint (s : Set ℝ) (f : ℝ → Torus → ℝ) :=
  ∀ r ∈ s, ∀ x : Torus, ContinuousAt f.uncurry (r,x)

theorem slice {s : Set ℝ} {f : ℝ → Torus → ℝ} (hf : Joint s f) {r : ℝ} (hr : r ∈ s) :
    Continuous (f r) := continuous_iff_continuousAt.mpr fun x =>
  (hf r hr x).comp (continuousAt_const.prodMk continuousAt_id)

private theorem compact_bound {s : Set ℝ} (ho : IsOpen s) {f : ℝ → Torus → ℝ} (hf : Joint s f)
    {r : ℝ} (hr : r ∈ s) : ∃ K ∈ 𝓝 r, K ⊆ s ∧ ∃ B : ℝ, ∀ y ∈ K, ∀ x, ‖f y x‖ ≤ B := by
  obtain ⟨K,hK,hrK,hKs⟩ := exists_compact_subset ho hr
  have hc : ContinuousOn (fun p : ℝ × Torus => ‖f p.1 p.2‖) (K ×ˢ univ) :=
    fun p hp => (hf p.1 (hKs hp.1) p.2).norm.continuousWithinAt
  obtain ⟨B,hB⟩ := (hK.prod isCompact_univ).bddAbove_image hc
  exact ⟨K,mem_interior_iff_mem_nhds.mp hrK,hKs,B,fun y hy x => hB ⟨(y,x),⟨hy,mem_univ _⟩,rfl⟩⟩

theorem mean_cont {s : Set ℝ} (ho : IsOpen s) {f : ℝ → Torus → ℝ}
    (hf : Joint s f) {r : ℝ} (hr : r ∈ s) : ContinuousAt (fun y => ∫ x, f y x ∂haar) r := by
  obtain ⟨K,hK,hKs,B,hB⟩ := compact_bound ho hf hr
  apply continuousAt_of_dominated (bound := fun _ => B)
  · filter_upwards [hK] with y hy using (slice hf (hKs hy)).aestronglyMeasurable
  · filter_upwards [hK] with y hy using Eventually.of_forall (hB y hy)
  · exact integrable_const _
  · apply Eventually.of_forall
    intro x
    have he : ContinuousAt (fun t : ℝ => (t,x)) r := continuousAt_id.prodMk continuousAt_const
    exact (hf r hr x).comp (f := fun t : ℝ => (t,x)) he

theorem mean_deriv {s : Set ℝ} (ho : IsOpen s) {f df : ℝ → Torus → ℝ}
    (hf : Joint s f) (hg : Joint s df) (hd : ∀ y ∈ s, ∀ x, HasDerivAt (fun t => f t x) (df y x) y)
    {r : ℝ} (hr : r ∈ s) :
    HasDerivAt (fun y => ∫ x, f y x ∂haar) (∫ x, df r x ∂haar) r := by
  obtain ⟨K,hK,hKs,B,hB⟩ := compact_bound ho hg hr
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := f) (F' := df) (bound := fun _ => B)
    hK ?_ ((slice hf hr).integrable_of_hasCompactSupport (.of_compactSpace _)) (slice hg hr).aestronglyMeasurable
    (Eventually.of_forall fun x y hy => hB y hy x) (integrable_const _) (Eventually.of_forall fun x y hy => hd y (hKs hy) x)).2
  filter_upwards [hK] with y hy using (slice hf (hKs hy)).aestronglyMeasurable

end Holland.Counterexample.Green
