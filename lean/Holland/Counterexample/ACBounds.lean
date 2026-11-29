-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Holland.Counterexample.ACSequence
import Mathlib.Tactic

/-! # Uniform tail and exact mass of the analytic partial squares -/

@[expose] public noncomputable section

namespace Holland.Counterexample.ACSequence

open AnalyticFactor MeasureTheory Filter
open scoped Topology

theorem square_const (s : ℕ) :
    (square s).coeff 0 = (1-(1/4:ℝ)^s)/3 := by
  induction s with
  | zero => simp [square, partialPoly, Laurent.autocorrelation]
  | succ s ih =>
    have hzero : (mixed s).coeff 0 = 0 := by
      by_contra h
      exact (lt_irrefl (0:ℤ)) (mixed_positive s 0 (Finsupp.mem_support_iff.mpr h))
    have ht := term_norm s
    rw [square_integral] at ht
    change (termSquare s).coeff 0 = _ at ht
    simp only [expand_square, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, LaurentPolynomial.invert_apply,
      neg_zero, hzero, ht, ih, add_zero, weight]
    rw [← pow_mul, Nat.mul_comm, pow_mul, show (1/2:ℝ)^2 = 1/4 by norm_num, pow_succ]
    ring

def tailBound (s : ℕ) := 2*(1/2:ℝ)^s

theorem tendsto_tail : Tendsto tailBound atTop (𝓝 0) := by
  change Tendsto (fun s : ℕ => 2*(1/2:ℝ)^s) atTop (𝓝 0)
  simpa only [tailBound, mul_zero] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num)).const_mul 2

theorem block_tail {s t : ℕ} (hst : s ≤ t) (k : ℕ) :
    spectrumBlockSum (square t) k ≤ spectrumBlockSum (square s) k + tailBound s - tailBound t := by
  induction t,hst using Nat.le_induction with
  | base => linarith
  | succ t hst ih =>
    have hw : weight t ≤ 1 := pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    have hs := block_succ_le t k
    have hsq := mul_le_of_le_one_right (weight_pos t).le hw
    have hd : tailBound t - tailBound (t+1) = 2*weight t := by
      simp only [tailBound, weight, pow_succ]
      ring
    nlinarith

theorem block_from_degree {s t : ℕ} (hst : s ≤ t) (k : ℕ) (hk : degreeBound (square s) < 2^k) :
    spectrumBlockSum (square t) k ≤ tailBound s := by
  have hh := block_tail hst k
  rw [spectrumBlockSum_eq_zero_of_within (within_degreeBound (square s)) (by exact_mod_cast hk), zero_add] at hh
  exact hh.trans (sub_le_self _ (by unfold tailBound; positivity))

end Holland.Counterexample.ACSequence
