-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Holland.Estimates.HausdorffYoung
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.Analysis.Convex.Integral
import Mathlib.Tactic

/-! # Hölder and Jensen for the positive real part on a single circle -/

@[expose] public noncomputable section
namespace Holland.Estimates
open MeasureTheory Set

private theorem contInt {f : Torus → ℝ} (h : Continuous f) : Integrable f haar :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem mean_power_le (u : Torus → ℝ) (hu : Continuous u) (hpos : ∀ x, 0 ≤ u x)
    {α : ℝ} (hα : α ∈ Icc 0 1) :
    (∫ x, u x ^ α ∂haar) ≤ (∫ x, u x ∂haar)^α :=
  (Real.concaveOn_rpow hα.1 hα.2).le_map_integral (Real.continuous_rpow_const hα.1).continuousOn
    isClosed_Ici (Filter.Eventually.of_forall hpos) (contInt hu)
    (contInt ((Real.continuous_rpow_const hα.1).comp hu))

theorem mean_geometric_le (g u : Torus → ℝ) (hg : Continuous g) (hu : Continuous u)
    (hg0 : ∀ x, 0 ≤ g x) (hu0 : ∀ x, 0 ≤ u x) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a+b=1) : (∫ x, g x^a * u x^b ∂haar) ≤ (∫ x, g x ∂haar)^a * (∫ x, u x ∂haar)^b := by
  have hc : (a⁻¹).HolderConjugate b⁻¹ := by
    apply Real.holderConjugate_iff.mpr
    refine ⟨(one_lt_inv₀ ha).mpr (by linarith),?_⟩
    simpa [one_div] using hab
  have gc := (Real.continuous_rpow_const ha.le).comp hg
  have uc := (Real.continuous_rpow_const hb.le).comp hu
  have est := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := haar) hc
    (f := fun x => g x^a) (g := fun x => u x^b)
    (Filter.Eventually.of_forall fun x => Real.rpow_nonneg (hg0 x) _)
    (Filter.Eventually.of_forall fun x => Real.rpow_nonneg (hu0 x) _)
    (gc.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (uc.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  simpa [← Real.rpow_mul (hg0 _), ← Real.rpow_mul (hu0 _),ha.ne',hb.ne',one_div] using est

end Holland.Estimates
