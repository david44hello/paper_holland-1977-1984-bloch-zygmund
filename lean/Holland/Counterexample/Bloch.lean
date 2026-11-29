-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Holland.Counterexample.TaylorDerivative
public import Holland.Counterexample.BlockMajorant
public import Holland.Estimates.FourierPolynomial
import Mathlib.Tactic

/-! # Bloch regularity from the dyadic masses of a probability measure -/

@[expose] public noncomputable section

namespace Holland.Counterexample

open MeasureTheory Filter Set
open scoped Topology

private def a (μ : Measure Torus) (n : ℕ) : ℂ := if n=0 then 1 else 2*fsCoeff μ n

private theorem coeff_bound (μ : Measure Torus) [IsProbabilityMeasure μ] (n : ℕ) :
    ‖a μ n‖ ≤ 2 := by
  by_cases h : n=0
  · simp [a,h]
  · simp only [a,h,if_false,norm_mul]
    norm_num
    exact Estimates.norm_fsCoeff_le_one μ _

theorem differentiableOn_herglotz (μ : Measure Torus) [IsProbabilityMeasure μ] :
    DifferentiableOn ℂ (herglotz μ) disc := fun z hz =>
  (taylor_hasDerivAt (herglotz_taylor μ) (coeff_bound μ) hz).differentiableAt.differentiableWithinAt

theorem bloch_weight_le_kernel (μ : Measure Torus) [IsProbabilityMeasure μ]
    {B : ℝ} (hb : ∀ k, blockSum μ k ≤ B) {z : ℂ} (hz : z ∈ disc) :
    blochWeight (herglotz μ) z ≤ 8 * ∑' k, blockSum μ k * dyadicKernel (1-‖z‖) k := by
  let r := ‖z‖
  have hr : 0 ≤ r := norm_nonneg _
  have hr1 : r < 1 := by simpa [disc,r] using hz
  have hscale : 0 ≤ 1-r^2 := by nlinarith [sq_nonneg (1-r), mul_nonneg (sub_nonneg.mpr hr1.le) (show 0 ≤ 1+r by linarith)]
  let d (n : ℕ) := a μ n * ((n:ℂ)*z^(n-1))
  let g (n : ℕ) := ((1-r^2 : ℝ):ℂ) * d n
  have hg (n : ℕ) : 0 ≤ ‖g n‖ := norm_nonneg _
  have hg0 : ‖g 0‖ = 0 := by simp [g,d]
  have hw := weightedKernel_summable (sub_pos.mpr hr1) (blockSum_nonneg μ) hb
  have hbound (k : ℕ) :
      ∑ n ∈ dyadicBlock k, ‖g n‖ ≤ 8*(blockSum μ k * dyadicKernel (1-r) k) := by
    have c := compare_block (c := fun n => ‖fsCoeff μ (n:ℤ)‖)
      (A := 8 * dyadicKernel (1-r) k) (k := k) (f := fun n => ‖g n‖) (fun n hn => by
        have hp : n ≠ 0 := by
          have h₁ := (Finset.mem_Ico.mp hn).1
          have h₂ : 0 < (2:ℕ)^k := by positivity
          omega
        simp only [g, d, a, hp, if_false, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg hscale, Complex.norm_natCast, norm_pow]
        have hrad := radial_weight_le_min hr hr1 hn
        change (1-r^2)*(‖(2:ℂ)‖*‖fsCoeff μ n‖*((n:ℝ)*r^(n-1))) ≤ _
        rw [show ‖(2:ℂ)‖ = (2:ℝ) by norm_num]
        unfold dyadicKernel
        nlinarith [mul_le_mul_of_nonneg_right hrad (norm_nonneg (fsCoeff μ n))])
    calc
      _ ≤ _ := c
      _ = _ := by rw [blockSum]; ring
  have bounds := sum_from_block_bounds hg hg0 (hw.mul_left 8) hbound
  have hder := (taylor_hasDerivAt (herglotz_taylor μ) (coeff_bound μ) hz).deriv
  calc
    blochWeight (herglotz μ) z = (1-r^2)*‖∑' n, d n‖ := by rw [blochWeight,hder]; rfl
    _ = ‖∑' n, g n‖ := by simp only [g,tsum_mul_left,norm_mul,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg hscale]
    _ ≤ ∑' n, ‖g n‖ := norm_tsum_le_tsum_norm bounds.1
    _ ≤ _ := by simpa only [tsum_mul_left] using bounds.2

theorem bloch_of_bounded_blocks (μ : Measure Torus) [IsProbabilityMeasure μ]
    {B : ℝ} (hb : ∀ k, blockSum μ k ≤ B) : Bloch (herglotz μ) := by
  refine ⟨differentiableOn_herglotz μ,32*B,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  have hr : ‖z‖ < 1 := by simpa [disc] using hz
  have h := weightedKernel_le (sub_pos.mpr hr) (blockSum_nonneg μ) hb
  linarith [bloch_weight_le_kernel μ hb hz]

theorem littleBloch_of_block_decay (μ : Measure Torus) [IsProbabilityMeasure μ]
    {B : ℝ} (hb : ∀ k, blockSum μ k ≤ B) (ht : Tendsto (blockSum μ) atTop (𝓝 0)) :
    LittleBloch (herglotz μ) := by
  refine ⟨bloch_of_bounded_blocks μ hb,?_⟩
  intro ε hε
  obtain ⟨δ,hd,H⟩ := weightedKernel_small (blockSum_nonneg μ) hb ht
    (show 0 < ε/8 by positivity)
  refine ⟨1-δ,by linarith,?_⟩
  intro z hz hclose
  have hr : ‖z‖ < 1 := by simpa [disc] using hz
  have hs := H (1-‖z‖) (by linarith) (by linarith)
  linarith [bloch_weight_le_kernel μ hb hz]

end Holland.Counterexample
