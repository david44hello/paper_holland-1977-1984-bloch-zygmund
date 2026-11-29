-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Holland.Counterexample.ACStep
import Mathlib.Tactic

/-! # The finite partial sums of the absolutely continuous counterexample -/

@[expose] public noncomputable section

namespace Holland.Counterexample.ACSequence

open AnalyticFactor MeasureTheory Filter
open scoped Topology

def weight (s : ℕ) : ℝ := (1/2 : ℝ)^(s+1)
theorem weight_pos (s : ℕ) : 0 < weight s := by unfold weight; positivity
def tolerance (a : Spectrum) : ℝ := (1 + max 0 (spectrumMass a))⁻¹
theorem tolerance_pos (a : Spectrum) : 0 < tolerance a := by unfold tolerance; positivity

def chooseFactor (s : ℕ) (a : Spectrum) :=
  (exists_smallFactor (((s:ℝ)+1)/(weight s)^4) (tolerance_pos a)).choose

theorem chooseFactor_spec (s : ℕ) (a : Spectrum) :
    SmallFactor (chooseFactor s a) (((s:ℝ)+1)/(weight s)^4) (tolerance a) :=
  (exists_smallFactor (((s:ℝ)+1)/(weight s)^4) (tolerance_pos a)).choose_spec

def partialPoly : ℕ → Spectrum
  | 0 => 0
  | n+1 => partialPoly n + increment (partialPoly n) (chooseFactor n (partialPoly n)) (weight n)

def term (s : ℕ) := increment (partialPoly s) (chooseFactor s (partialPoly s)) (weight s)

theorem partial_succ (s : ℕ) : partialPoly (s+1) = partialPoly s + term s := rfl

theorem partial_sum (s : ℕ) : partialPoly s = ∑ i ∈ Finset.range s, term i := by
  induction s with
  | zero => simp [partialPoly]
  | succ s ih => rw [partial_succ, ih, Finset.sum_range_succ]

theorem term_nonnegative (s : ℕ) : Laurent.CoeffNonneg (term s) :=
  (coeffNonnegative_atom _ (weight_pos s).le).mul
    (coeffNonnegative_dilate (chooseFactor_spec s (partialPoly s)).nonnegative _)

theorem partial_nonnegative (s : ℕ) : Laurent.CoeffNonneg (partialPoly s) := by
  intro n
  rw [partial_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  exact Finset.sum_nonneg fun i _ => term_nonnegative i n

theorem term_high (s : ℕ) (n : ℤ) (hn : n ∈ (term s).coeff.support) :
    (degreeBound (partialPoly s) : ℤ) < n :=
  increment_high (chooseFactor_spec s (partialPoly s)).positiveSupport n hn

theorem partial_analytic (s : ℕ) : Analytic (partialPoly s) := by
  intro n hn
  by_contra! hneg
  apply Finsupp.mem_support_iff.mp hn
  rw [partial_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro i _
  by_contra hne
  have := term_high i n (Finsupp.mem_support_iff.mpr hne)
  omega

theorem atom_const (q : Spectrum) (w : ℝ) {l : ℤ} (hl : 0 < l) :
    (atom 0 w * dilate l q).coeff 0 = w*q.coeff 0 := by
  have hwithin : Within (atom 0 w) 0 := by
    intro n hn
    rw [← atom_mem hn, abs_zero]
  rw [constant_mul_dilate _ hwithin (by decide) hl]
  simp only [atom, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_true]

theorem term_norm (s : ℕ) : (∫ x, ‖Laurent.eval (term s) x‖^2 ∂haar) = (weight s)^2 := by
  have H := (chooseFactor_spec s (partialPoly s)).unitEnergy
  rw [square_integral] at H
  rw [square_integral, term, increment_square, atom_const _ _ (by unfold carrierScale; positivity), H, mul_one]

theorem term_fourth (s : ℕ) : (s:ℝ)+1 ≤ ((Laurent.autocorrelation (term s))^2).coeff 0 := by
  let b := chooseFactor s (partialPoly s)
  have H := (chooseFactor_spec s (partialPoly s)).fourth
  rw [fourth_integral] at H
  have hu : 0 < (weight s)^4 := pow_pos (weight_pos s) _
  have h := (div_le_iff₀ hu).mp H
  rw [term, increment_square, mul_pow, ← map_pow]
  have ha : atom 0 ((weight s)^2)^2 = atom 0 ((weight s)^4) := by
    rw [sq, atom, AddMonoidAlgebra.single_mul_single]
    simp only [zero_add, atom]
    congr 1
    ring
  rw [ha, atom_const _ _ (by unfold carrierScale; positivity)]
  linarith

def square (s : ℕ) := Laurent.autocorrelation (partialPoly s)
def termSquare (s : ℕ) := Laurent.autocorrelation (term s)
def mixed (s : ℕ) := term s * LaurentPolynomial.invert (partialPoly s)

theorem expand_square (s : ℕ) :
    square (s+1) = square s + termSquare s + mixed s + LaurentPolynomial.invert (mixed s) := by
  simp only [square, partial_succ, termSquare, mixed, Laurent.autocorrelation, map_add, map_mul,
    LaurentPolynomial.involutive_invert (partialPoly s)]
  ring

theorem square_nonnegative (s : ℕ) : Laurent.CoeffNonneg (square s) :=
  (partial_nonnegative s).mul (coeffNonnegative_invert (partial_nonnegative s))

theorem termSquare_nonnegative (s : ℕ) : Laurent.CoeffNonneg (termSquare s) :=
  (term_nonnegative s).mul (coeffNonnegative_invert (term_nonnegative s))

theorem mixed_nonnegative (s : ℕ) : Laurent.CoeffNonneg (mixed s) :=
  (term_nonnegative s).mul (coeffNonnegative_invert (partial_nonnegative s))

theorem square_monotone (k : ℤ) : Monotone (fun s => (square s).coeff k) := by
  apply monotone_nat_of_le_succ
  intro s
  simp only [expand_square, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, LaurentPolynomial.invert_apply]
  linarith [termSquare_nonnegative s k, mixed_nonnegative s k, mixed_nonnegative s (-k)]

theorem termSquare_le {s t : ℕ} (hst : s < t) (k : ℤ) :
    (termSquare s).coeff k ≤ (square t).coeff k := by
  refine le_trans ?_ (square_monotone k (show s+1 ≤ t by omega))
  simp only [expand_square, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, LaurentPolynomial.invert_apply]
  linarith [square_nonnegative s k, mixed_nonnegative s k, mixed_nonnegative s (-k)]

theorem mixed_positive (s : ℕ) (n : ℤ) (hn : n ∈ (mixed s).coeff.support) : 0 < n :=
  AnalyticFactor.mixed_positive (partial_analytic s) (chooseFactor_spec s (partialPoly s)).positiveSupport _ n hn

theorem mixed_rev_blocks (s k : ℕ) : spectrumBlockSum (LaurentPolynomial.invert (mixed s)) k = 0 := by
  unfold spectrumBlockSum
  apply Finset.sum_eq_zero
  intro n _
  rw [LaurentPolynomial.invert_apply]
  by_contra h
  have := mixed_positive s _ (Finsupp.mem_support_iff.mpr h)
  omega

theorem mixed_blocks_le (s k : ℕ) : spectrumBlockSum (mixed s) k ≤ weight s := by
  have h := mixed_blocks (partial_analytic s) (partial_nonnegative s)
    (chooseFactor_spec s (partialPoly s)).positiveSupport (weight_pos s).le (tolerance_pos _).le
    (chooseFactor_spec s (partialPoly s)).analyticBlocks k
  apply h.trans
  have hh : spectrumMass (partialPoly s) * tolerance (partialPoly s) ≤ 1 := by
    rw [tolerance, ← div_eq_mul_inv, div_le_one (by positivity : 0 < 1 + max 0 (spectrumMass (partialPoly s)))]
    linarith [le_max_right 0 (spectrumMass (partialPoly s))]
  calc
    _ = weight s * (spectrumMass (partialPoly s)*tolerance (partialPoly s)) := by ring
    _ ≤ _ := mul_le_of_le_one_right (weight_pos s).le hh

theorem block_add (a b : Spectrum) (k : ℕ) :
    spectrumBlockSum (a+b) k = spectrumBlockSum a k + spectrumBlockSum b k := by
  simp only [spectrumBlockSum, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Finset.sum_add_distrib]

theorem block_succ_le (s k : ℕ) : spectrumBlockSum (square (s+1)) k ≤
    spectrumBlockSum (square s) k + (weight s ^ 2 + weight s) := by
  have hs := increment_square_blocks (partialPoly s) _ (weight s) (k := k) (chooseFactor_spec s (partialPoly s)).squareBlocks
  change spectrumBlockSum (termSquare s) k ≤ weight s ^ 2 at hs
  simp only [expand_square, block_add, mixed_rev_blocks, add_zero]
  linarith [mixed_blocks_le s k]

end Holland.Counterexample.ACSequence
