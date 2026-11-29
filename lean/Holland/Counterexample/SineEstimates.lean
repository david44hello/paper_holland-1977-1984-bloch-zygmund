-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Holland.Counterexample.Primitive
public import Holland.Counterexample.BlockMajorant
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-! # Dyadic estimate for the second difference of the periodic primitive -/

@[expose] public noncomputable section

namespace Holland.Counterexample

open MeasureTheory

private def sineDiff (x y : ℝ) := Real.sin (x+y) + Real.sin (x-y) - 2*Real.sin x

private theorem abs_sineDiff (x y : ℝ) : |sineDiff x y| ≤ min 4 (y^2) := by
  have he : sineDiff x y = (-4)*Real.sin x * Real.sin (y/2)^2 := by
    rw [sineDiff,Real.sin_add,Real.sin_sub,Real.sin_sq_eq_half_sub,
      show 2*(y/2) = y by ring]
    ring
  rw [he, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (Real.sin (y/2)))]
  rw [show |(-4:ℝ)| = 4 by norm_num]
  have hs := Real.abs_sin_le_one x
  have h₁ := Real.sin_sq_le_one (y/2)
  have h₂ := Real.sin_sq_le_sq (x := y/2)
  apply le_min <;> nlinarith [mul_nonneg (sub_nonneg.mpr hs) (sq_nonneg (Real.sin (y/2)))]

private def gapTerm (ν : Measure Torus) (θ h : ℝ) (n : ℕ) : ℝ :=
  (fsCoeff ν n).re / n * sineDiff ((n:ℝ)*θ) ((n:ℝ)*h)

private theorem gapTerm_succ (ν : Measure Torus) (θ h : ℝ) (j : ℕ) :
    gapTerm ν θ h (j+1) =
      primitiveSineTerm ν (θ+h) j + primitiveSineTerm ν (θ-h) j - 2*primitiveSineTerm ν θ j := by
  simp only [gapTerm, primitiveSineTerm, sineDiff, Nat.cast_add_one, mul_add, mul_sub]
  ring

private theorem gapTerm_block (ν : Measure Torus) (θ h : ℝ) (hh : 0<h)
    {n k : ℕ} (hn : n ∈ dyadicBlock k) :
    |gapTerm ν θ h n| ≤ (4*h*dyadicKernel h k)*‖fsCoeff ν n‖ := by
  obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hn
  have hlo : (2:ℝ)^k ≤ n := by exact_mod_cast hl
  have hhi : (n:ℝ) ≤ 2*(2:ℝ)^k := by
    rw [pow_succ] at hu; exact_mod_cast (by omega : n ≤ 2*2^k)
  have hpow : (0:ℝ) < 2^k := by positivity
  have hpos := hpow.trans_le hlo
  have hfactor : min 4 (((n:ℝ)*h)^2) / n ≤ 4*h*dyadicKernel h k := by
    unfold dyadicKernel
    rw [mul_min_of_nonneg _ _ (by positivity : 0 ≤ 4*h)]
    apply le_min
    · rw [div_le_iff₀ hpos]
      refine (min_le_right _ _).trans ?_
      nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr hhi) hpos.le) (sq_nonneg h),
        mul_nonneg (mul_nonneg hpow.le hpos.le) (sq_nonneg h)]
    · rw [← div_eq_mul_inv, div_le_div_iff₀ hpos (mul_pos hpow hh)]
      calc
        _ ≤ 4*(2^k*h) := mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
        _ ≤ _ := by nlinarith [mul_nonneg (sub_nonneg.mpr hlo) hh.le]
  rw [gapTerm, abs_mul, abs_div, abs_of_pos hpos]
  calc
    _ ≤ (‖fsCoeff ν n‖ / n) * min 4 (((n:ℝ)*h)^2) := by
      gcongr
      · exact Complex.abs_re_le_norm _
      · exact abs_sineDiff _ _
    _ = (min 4 (((n:ℝ)*h)^2) / n)*‖fsCoeff ν n‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hfactor (norm_nonneg _)

theorem sineDifference_sum_le (ν : Measure Torus) {B : ℝ} (hb : ∀ k, blockSum ν k ≤ B)
    (θ : ℝ) {h : ℝ} (hh : 0<h) :
    (∑' j : ℕ, |primitiveSineTerm ν (θ+h) j + primitiveSineTerm ν (θ-h) j -
      2*primitiveSineTerm ν θ j|) ≤ (4*h)*(∑' k, blockSum ν k*dyadicKernel h k) := by
  let f := fun n => |gapTerm ν θ h n|
  have hz : f 0 = 0 := by simp [f,gapTerm]
  have hs := weightedKernel_summable hh (blockSum_nonneg ν) hb
  have hblock (k : ℕ) : ∑ n ∈ dyadicBlock k, f n ≤ (4*h)*(blockSum ν k*dyadicKernel h k) := by
    calc
      _ ≤ (4*h*dyadicKernel h k) * ∑ n ∈ dyadicBlock k, ‖fsCoeff ν (n:ℤ)‖ :=
        compare_block (fun n hn => gapTerm_block ν θ h hh hn)
      _ = _ := by rw [blockSum]; ring
  have H := sum_from_block_bounds (fun n => abs_nonneg (gapTerm ν θ h n)) hz
    (hs.mul_left (4*h)) hblock
  have shift := H.1.sum_add_tsum_nat_add 1
  change (∑ i ∈ Finset.range 1, f i) + (∑' i : ℕ, f (i+1)) = ∑' n, f n at shift
  simp only [Finset.sum_range_one,hz,zero_add] at shift
  simp_rw [← gapTerm_succ]
  calc
    _ = ∑' n, f n := shift
    _ ≤ _ := by simpa only [tsum_mul_left] using H.2

end Holland.Counterexample
