-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Holland.Counterexample.DyadicProduct
public import Holland.Counterexample.Witness
import Mathlib.Algebra.Field.GeomSum
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-! # Dyadic estimates for the stabilized measure

Past stage s, a block above the radius of stage s starts empty and can acquire
at most 1/(s+1) at any later step. A whole finite block agrees with the limit
as soon as the stage radius contains it.
-/

@[expose] public noncomputable section

namespace Holland.Counterexample.Construction

open Filter MeasureTheory
open scoped Topology

theorem density_block_succ_le (t k : ℕ) :
    spectrumBlockSum (density (t+1)) k ≤
      max (spectrumBlockSum (density t) k) (1 / ((t : ℝ)+1)) := by
  rw [density_succ]
  have hR : 0 < R t := lt_of_lt_of_le (by decide : 0 < 2) (size_ge_two t)
  exact (spectrumBlockSum_squareProduct_le (coeff_nonneg_density t) (within_density t)
    (dilation_gap t) hR k).trans (max_le_max_left _ (mass_div_harmonic t))

theorem density_block_tail_le {s t k : ℕ} (hst : s ≤ t) (hk : radius s < 2^k) :
    spectrumBlockSum (density t) k ≤ 1 / ((s : ℝ)+1) := by
  induction t, hst using Nat.le_induction with
  | base =>
    rw [spectrumBlockSum_eq_zero_of_within (within_density s) (by exact_mod_cast hk)]
    positivity
  | succ t hst ih =>
    refine (density_block_succ_le t k).trans (max_le ih ?_)
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hst)

theorem blockSum_eq_density_block {t k : ℕ} (hk : 2^(k+1) ≤ radius t) :
    blockSum μ k = spectrumBlockSum (density t) k := by
  apply Finset.sum_congr rfl
  intro n hn
  have hupper := (Finset.mem_Ico.mp (show n ∈ Finset.Ico (2^k) (2^(k+1)) from hn)).2
  have hn' : |(n : ℤ)| ≤ (radius t : ℤ) := by
    rw [abs_of_nonneg (Int.natCast_nonneg _)]
    exact_mod_cast hupper.le.trans hk
  rw [fsCoeff_on_radius t n hn', Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (coeff_nonneg_density t n)]

/-- Uniform tail estimate at all blocks above a chosen stage's support. -/
theorem blockSum_tail_le (s k : ℕ) (hk : radius s < 2^k) :
    blockSum μ k ≤ 1 / ((s : ℝ)+1) := by
  let t := max s (2^(k+1))
  have ht : t ≤ radius t := radius_strictMono.le_apply
  rw [blockSum_eq_density_block ((le_max_right s (2^(k+1))).trans ht)]
  exact density_block_tail_le (le_max_left _ _) hk

theorem blockSum_le_one (k : ℕ) : blockSum μ k ≤ 1 := by
  have hk : radius 0 < 2^k := by change 0 < (2 : ℕ)^k; positivity
  simpa using blockSum_tail_le 0 k hk

theorem tendsto_blockSum_zero : Tendsto (blockSum μ) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨s,hs⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat
    (𝕜 := ℝ)).eventually_lt_const hε |>.exists
  refine ⟨radius s, fun k hk => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (blockSum_nonneg μ k)]
  exact (blockSum_tail_le s k (hk.trans_lt Nat.lt_two_pow_self)).trans_lt hs

end Holland.Counterexample.Construction

namespace Holland.Counterexample

open Filter MeasureTheory
open scoped Topology

private theorem card_positive_block (k : ℕ) : (dyadicBlock k).card = 2^k := by
  simp only [dyadicBlock, Nat.card_Ico, pow_succ]
  omega

/-- Normalized sum of the characters in a single block, centered at x. -/
private def blockKernel (x : Torus) (k : ℕ) (y : Torus) : ℂ :=
  (∑ n ∈ dyadicBlock k, fourier (n : ℤ) (x-y)) / (2 : ℂ)^k

private theorem continuous_blockKernel (x : Torus) (k : ℕ) : Continuous (blockKernel x k) := by
  unfold blockKernel
  have hxy : Continuous (fun y : Torus => x-y) := continuous_const.sub continuous_id
  exact (continuous_finsetSum (dyadicBlock k) fun n _ =>
    (@fourier (1 : ℝ) (n : ℤ)).continuous.comp hxy).div_const _

private theorem blockKernel_diag (x : Torus) (k : ℕ) : blockKernel x k x = 1 := by
  simp only [blockKernel, sub_self, fourier_eval_zero, Finset.sum_const, nsmul_eq_mul, mul_one,
    card_positive_block, Nat.cast_pow, Nat.cast_ofNat, div_self (pow_ne_zero k (by norm_num : (2:ℂ) ≠ 0))]

private theorem norm_blockKernel_le (x y : Torus) (k : ℕ) : ‖blockKernel x k y‖ ≤ 1 := by
  rw [blockKernel, norm_div, norm_pow, Complex.norm_ofNat, div_le_iff₀ (by positivity), one_mul]
  exact (norm_sum_le _ _).trans_eq (by
    simp only [fourier_apply, Circle.norm_coe, Finset.sum_const, nsmul_eq_mul, mul_one,
      card_positive_block, Nat.cast_pow, Nat.cast_ofNat])

private theorem tendsto_div_two_pow (C : ℝ) : Tendsto (fun k : ℕ => C/2^k) atTop (𝓝 0) := by
  simpa only [div_eq_mul_inv, inv_pow, mul_zero] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (2 : ℝ)⁻¹)
      (by norm_num)).const_mul C

private theorem tendsto_blockKernel (x y : Torus) :
    Tendsto (fun k => blockKernel x k y) atTop
      (𝓝 (({x} : Set Torus).indicator (fun _ => (1 : ℂ)) y)) := by
  classical
  by_cases hy : y = x
  · subst y
    simpa only [blockKernel_diag, Set.indicator_of_mem (Set.mem_singleton _)] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℂ)) atTop (𝓝 1))
  rw [Set.indicator_of_notMem (show y ∉ ({x} : Set Torus) from hy)]
  let z : ℂ := AddCircle.toCircle (x-y)
  have hz : z ≠ 1 := by
    intro h
    have hc : AddCircle.toCircle (x-y) = AddCircle.toCircle (0 : Torus) :=
      Subtype.ext (by simpa only [z, AddCircle.toCircle_zero, Circle.coe_one] using h)
    exact hy (sub_eq_zero.mp (AddCircle.injective_toCircle one_ne_zero hc)).symm
  have hu : ‖z‖ = 1 := Circle.norm_coe _
  apply squeeze_zero_norm _ (tendsto_div_two_pow (2 / ‖z-1‖))
  intro k
  have hg : (∑ n ∈ dyadicBlock k, fourier (n : ℤ) (x-y)) =
      (z^(2^(k+1)) - z^(2^k)) / (z-1) := by
    simpa only [dyadicBlock, fourier_apply, AddCircle.toCircle_zsmul, Circle.coe_zpow,
      zpow_natCast, Circle.coe_pow, z] using
      geom_sum_Ico hz (show (2 : ℕ)^k ≤ 2^(k+1) by rw [pow_succ]; omega)
  rw [blockKernel, hg, norm_div, norm_pow, Complex.norm_ofNat, norm_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  exact (norm_sub_le _ _).trans_eq (by norm_num [norm_pow, hu])

private theorem norm_integral_blockKernel (ν : Measure Torus) [IsFiniteMeasure ν] (x : Torus)
    (k : ℕ) : ‖∫ y, blockKernel x k y ∂ν‖ ≤ blockSum ν k / (2 : ℝ)^k := by
  have hshift (n : ℤ) (y : Torus) : fourier n (x-y) = fourier n x * fourier (-n) y := by
    simp only [fourier_apply, sub_eq_add_neg, smul_add, smul_neg, neg_smul,
      AddCircle.toCircle_add, Circle.coe_mul]
  simp only [blockKernel, integral_div, hshift]
  rw [integral_finsetSum, norm_div, norm_pow, Complex.norm_ofNat]
  · apply div_le_div_of_nonneg_right _ (by positivity)
    simp_rw [integral_const_mul]
    exact (norm_sum_le _ _).trans_eq (by
      simp only [blockSum, fsCoeff, norm_mul, fourier_apply, Circle.norm_coe, one_mul])
  · intro n _
    exact ((fourier (-(n : ℤ))).continuous.const_mul (fourier (n : ℤ) x)).integrable_of_hasCompactSupport
      (.of_compactSpace _)

/-- A uniform bound on the sums of absolute Fourier coefficients over positive
dyadic blocks suffices to exclude every point mass of a finite measure. -/
theorem nullSingletonClass_of_blockSum_le (ν : Measure Torus) [IsFiniteMeasure ν] (C : ℝ)
    (hC : ∀ k, blockSum ν k ≤ C) : NullSingletonClass ν := by
  constructor
  intro x
  have hlim := tendsto_integral_of_dominated_convergence (μ := ν) (F := blockKernel x)
    (f := ({x} : Set Torus).indicator (fun _ => (1 : ℂ))) (fun _ => (1 : ℝ))
    (fun k => (continuous_blockKernel x k).aestronglyMeasurable) (integrable_const _)
    (fun k => Filter.Eventually.of_forall fun y => norm_blockKernel_le x y k)
    (Filter.Eventually.of_forall (tendsto_blockKernel x))
  have hz : Tendsto (fun k => ∫ y, blockKernel x k y ∂ν) atTop (𝓝 0) := by
    apply squeeze_zero_norm _ (tendsto_div_two_pow C)
    intro k
    exact (norm_integral_blockKernel ν x k).trans
      (div_le_div_of_nonneg_right (hC k) (by positivity))
  have he := tendsto_nhds_unique hlim hz
  rw [integral_indicator_const (1 : ℂ) (measurableSet_singleton x)] at he
  have hr : ((ν.real {x} : ℝ) : ℂ) = 0 := by
    simpa only [Complex.real_smul, mul_one] using he
  exact (measureReal_eq_zero_iff (measure_ne_top ν _)).mp (Complex.ofReal_eq_zero.mp hr)

theorem Construction.nullSingleton_measure : NullSingletonClass (Construction.μ : Measure Torus) :=
  nullSingletonClass_of_blockSum_le _ 1 Construction.blockSum_le_one

end Holland.Counterexample
