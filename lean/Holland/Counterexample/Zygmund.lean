-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Holland.Counterexample.Primitive
public import Holland.Counterexample.DyadicKernel
public import Holland.Counterexample.SineEstimates
import Mathlib.Tactic

/-! # Zygmund estimates for the primitive of the constructed measure

The sum of the absolute second differences of the sine terms bounds the
second difference of the CDF. After division by the step size, the resulting
bound tends to zero uniformly in the angle.
-/

@[expose] public noncomputable section

namespace Holland.Counterexample.Construction

open scoped Real

/-- The normalized primitive inherits the dyadic sine estimate at every positive step. -/
theorem secondDifference_primitive_le_weightedKernel (θ : ℝ) {h : ℝ} (hh : 0 < h) :
    |secondDifference (primitive μ) θ h| ≤
      (4/π)*h*(∑' k : ℕ, blockSum μ k * dyadicKernel h k) := by
  let d (j : ℕ) := primitiveSineTerm μ (θ+h) j + primitiveSineTerm μ (θ-h) j -
    2 * primitiveSineTerm μ θ j
  have hs : HasSum (fun j => (1/π)*d j) (secondDifference (primitive μ) θ h) := by
    unfold secondDifference
    have hsum := ((hasSum_primitive_sine (θ+h)).add (hasSum_primitive_sine (θ-h))).sub
      ((hasSum_primitive_sine θ).mul_left 2)
    apply hsum.congr_fun
    intro j
    dsimp only [d]
    ring
  calc
    |secondDifference (primitive μ) θ h| = ‖∑' j, (1/π)*d j‖ := by
      rw [hs.tsum_eq, Real.norm_eq_abs]
    _ ≤ ∑' j, ‖(1/π)*d j‖ := norm_tsum_le_tsum_norm hs.summable.norm
    _ = (1/π) * ∑' j, |d j| := by
      simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1/π),
        tsum_mul_left]
    _ ≤ (1/π) * ((4*h)*(∑' k : ℕ, blockSum μ k * dyadicKernel h k)) :=
      mul_le_mul_of_nonneg_left (sineDifference_sum_le μ blockSum_le_one θ hh) (by positivity)
    _ = _ := by ring

theorem littleZygmund_measure : LittleZygmund μ := by
  refine ⟨nullSingleton_measure, ?_⟩
  intro ε hε
  obtain ⟨δ,hδ,hsmall⟩ := weightedKernel_small (blockSum_nonneg μ) blockSum_le_one
    tendsto_blockSum_zero (show 0 < ε*π/4 by positivity)
  refine ⟨δ,hδ,?_⟩
  intro θ h hh hδh
  calc
    _ ≤ (4/π)*h*(∑' k : ℕ, blockSum μ k * dyadicKernel h k) :=
      secondDifference_primitive_le_weightedKernel θ hh
    _ ≤ (4/π)*h*(ε*π/4) :=
      mul_le_mul_of_nonneg_left (hsmall h hh hδh).le (by positivity)
    _ = ε*h := by field_simp [Real.pi_ne_zero] <;> ring

theorem zygmund_measure : Zygmund μ := by
  refine ⟨nullSingleton_measure, 16/π, ?_⟩
  intro θ h hh
  calc
    _ ≤ (4/π)*h*(∑' k : ℕ, blockSum μ k * dyadicKernel h k) :=
      secondDifference_primitive_le_weightedKernel θ hh
    _ ≤ (4/π)*h*(4*1) :=
      mul_le_mul_of_nonneg_left (weightedKernel_le hh (blockSum_nonneg μ) blockSum_le_one)
        (by positivity)
    _ = (16/π)*h := by ring

end Holland.Counterexample.Construction
