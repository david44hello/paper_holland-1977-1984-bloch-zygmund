-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Holland.Counterexample.ACStability
import Mathlib.Tactic

/-! # Zygmund regularity and square divergence for the completed analytic square -/

@[expose] public noncomputable section

namespace Holland.Counterexample.ACSequence

open AnalyticFactor MeasureTheory Filter
open scoped Topology

def adjusted (s : ℕ) : Spectrum := square s * atom 0 3 + atom 0 ((1/4:ℝ)^s)

theorem adjusted_coeff (s : ℕ) (n : ℤ) : (adjusted s).coeff n =
    (square s).coeff n * 3 + if 0 = n then (1/4:ℝ)^s else 0 := by
  simp only [adjusted, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, atom, AddMonoidAlgebra.coeff_mul_single_zero,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

theorem adjusted_zero (s : ℕ) : (adjusted s).coeff 0 = 1 := by
  rw [adjusted_coeff,square_const]
  simp

theorem adjusted_within (s : ℕ) : Within (adjusted s) (cutoff s) := by
  intro n hn
  by_contra! hbad
  have hn0 : n ≠ 0 := by rintro rfl; rw [abs_zero] at hbad; omega
  apply Finsupp.mem_support_iff.mp hn
  rw [adjusted_coeff, ite_eq_right (Ne.symm hn0), within_coeff_eq_zero (within_partialSquare s) hbad]
  ring

theorem adjusted_even (s : ℕ) : Laurent.CoeffEven (adjusted s) := by
  intro n
  simp only [adjusted_coeff, show (square s).coeff (-n) = (square s).coeff n from
    Laurent.coeffEven_autocorrelation (partialPoly s) n, zero_eq_neg, eq_comm (a := n) (b := 0)]

theorem adjusted_nonneg (s : ℕ) (x : Torus) : 0 ≤ (Laurent.eval (adjusted s) x).re := by
  have hAtom (v : ℝ) : Laurent.eval (atom 0 v) x = (v:ℂ) := by
    rw [atom, Laurent.eval_single, fourier_zero, mul_one]
  rw [adjusted, Laurent.eval_add, Laurent.eval_mul, hAtom, hAtom, square, Laurent.eval_autocorrelation]
  change 0 ≤ (((‖Laurent.eval (partialPoly s) x‖^2 : ℝ) : ℂ) * (3:ℝ) + (((1/4:ℝ)^s:ℝ):ℂ)).re
  rw [← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.ofReal_re]
  positivity

variable (ν : ProbabilityMeasure Torus)
variable (hν : ∀ n : ℤ, Tendsto (fun s => (((square s).coeff n * 3 : ℝ) : ℂ))
  atTop (𝓝 (fsCoeff ν n)))
include hν

theorem approximation : GeneralPrimitive.Approximation ν adjusted cutoff where
  within := adjusted_within
  even := adjusted_even
  nonneg := adjusted_nonneg
  normalized := adjusted_zero
  radius_tendsto := cutoff_strict.tendsto_atTop
  coeff_on_radius s n hc := by
    by_cases hn : n = 0
    · subst n
      simp only [fsCoeff_zero, adjusted_zero, Complex.ofReal_one]
    · rw [adjusted_coeff, ite_eq_right (Ne.symm hn), add_zero]
      apply tendsto_nhds_unique (hν n)
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop s] with t ht
      rw [square_stable ht hn hc]

theorem tendsto_blocks (k : ℕ) :
    Tendsto (fun s => spectrumBlockSum (square s) k * 3) atTop (𝓝 (blockSum ν k)) := by
  have H (n : ℕ) : Tendsto (fun s => (square s).coeff n * 3) atTop (𝓝 ‖fsCoeff ν n‖) := by
    have hs := (hν n).norm
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (square_nonnegative _ _) (by norm_num : (0:ℝ) ≤ 3))] using hs
  simpa only [spectrumBlockSum, Finset.sum_mul, blockSum] using
    (tendsto_finsetSum (dyadicBlock k) fun n _ => H n)

theorem block_decay : Tendsto (blockSum ν) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have ht : Tendsto (fun s => tailBound s * 3) atTop (𝓝 0) := by simpa using tendsto_tail.mul_const 3
  obtain ⟨s,hs⟩ := (ht.eventually_lt_const hε).exists
  refine ⟨degreeBound (square s),fun k hk => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (blockSum_nonneg ν k)]
  refine lt_of_le_of_lt (le_of_tendsto (tendsto_blocks ν hν k) ?_) hs
  filter_upwards [eventually_ge_atTop s] with t ht
  exact mul_le_mul_of_nonneg_right (block_from_degree ht k (hk.trans_lt Nat.lt_two_pow_self)) (by norm_num)

theorem square_divergence : ¬ Summable (fun n : ℤ => ‖fsCoeff ν n‖^2) := by
  intro h
  obtain ⟨s,hs⟩ := exists_nat_gt (∑' n : ℤ, ‖fsCoeff ν n‖^2)
  have hl (n : ℤ) : (termSquare s).coeff n ≤ ‖fsCoeff ν n‖ := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds (hν n).norm
    filter_upwards [eventually_gt_atTop s] with t ht
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (square_nonnegative _ _) (by norm_num : (0:ℝ) ≤ 3))]
    linarith [termSquare_le ht n, square_nonnegative t n]
  have he := term_fourth s
  change (s:ℝ)+1 ≤ ((termSquare s)^2).coeff 0 at he
  have hev : Laurent.CoeffEven (termSquare s) := Laurent.coeffEven_autocorrelation (term s)
  rw [Energy.coeff_zero_sq (termSquare s) hev] at he
  have hb := Finset.sum_le_sum (s := (termSquare s).coeff.support) (fun n _ =>
    pow_le_pow_left₀ (termSquare_nonnegative s n) (hl n) 2)
  have hu := h.sum_le_tsum (termSquare s).coeff.support (fun n _ => sq_nonneg _)
  linarith

end Holland.Counterexample.ACSequence
