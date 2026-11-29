-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Holland.Counterexample.ACBounds
public import Holland.Counterexample.GeneralPrimitive
import Mathlib.Tactic

/-! # Stabilization of the nonconstant digits of the analytic squares -/

@[expose] public noncomputable section

namespace Holland.Counterexample.ACSequence

open AnalyticFactor MeasureTheory Filter
open scoped Topology

def cutoff (s : ℕ) := degreeBound (partialPoly s)

theorem cutoff_strict : StrictMono cutoff := by
  apply strictMono_nat_of_lt_succ
  intro s
  have hnz : term s ≠ 0 := by
    intro hz
    have ht := term_norm s
    simp only [hz, Laurent.eval_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, integral_zero] at ht
    nlinarith [weight_pos s]
  obtain ⟨j,hj⟩ : ∃ j, (term s).coeff j ≠ 0 := by
    by_contra! hh
    exact hnz (LaurentPolynomial.ext fun j => (hh j).trans (by rfl))
  have ht := term_high s j (Finsupp.mem_support_iff.mpr hj)
  have hpos := lt_of_le_of_ne (term_nonnegative s j) (Ne.symm hj)
  have hp : j ∈ (partialPoly (s+1)).coeff.support := by
    apply Finsupp.mem_support_iff.mpr
    rw [partial_succ, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    linarith [partial_nonnegative s j]
  have hu := (le_abs_self j).trans (within_degreeBound _ j hp)
  exact_mod_cast ht.trans_le hu

theorem within_partialSquare (s : ℕ) : Within (square s) (cutoff s) := by
  intro n hn
  by_contra hg
  apply Finsupp.mem_support_iff.mp hn
  rw [square, Laurent.coeff_autocorrelation]
  apply Finset.sum_eq_zero
  intro j hj
  apply mul_eq_zero_of_right
  by_contra! hne
  have hm := Finsupp.mem_support_iff.mpr hne
  have h₁ := partial_analytic s j hj
  have h₂ := partial_analytic s (j-n) hm
  have h₃ := (le_abs_self j).trans (within_degreeBound _ j hj)
  have h₄ := (le_abs_self (j-n)).trans (within_degreeBound _ (j-n) hm)
  unfold cutoff at hg
  exact hg (abs_le.mpr ⟨by omega, by omega⟩)

theorem mixed_high (s : ℕ) {n : ℤ} (hn : n ∈ (mixed s).coeff.support) :
    (cutoff s : ℤ) < n := by
  by_contra! hc
  apply Finsupp.mem_support_iff.mp hn
  rw [mixed, term, mixed_eq, coeff_mul_dilate]
  apply Finset.sum_eq_zero
  intro j hj
  apply mul_eq_zero_of_left
  by_contra hm
  have hlo := (shiftedOld_bounds (partial_analytic s) (weight s) _ (Finsupp.mem_support_iff.mpr hm)).1
  have hjp := (chooseFactor_spec s (partialPoly s)).positiveSupport j hj
  have hL : 0 < carrierScale (partialPoly s) := by unfold carrierScale; positivity
  have hsep := mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ j by omega) hL.le
  rw [mul_one] at hsep
  have hg := offset_gap (partialPoly s)
  unfold cutoff at hc
  have he := scale_eq (partialPoly s)
  omega

theorem termSquare_low (s : ℕ) {n : ℤ} (hn : n ≠ 0) (hcut : |n| ≤ (cutoff s : ℤ)) :
    (termSquare s).coeff n = 0 := by
  rw [termSquare, term, increment_square, coeff_mul_dilate]
  apply Finset.sum_eq_zero
  intro j _
  apply mul_eq_zero_of_left
  by_contra hh
  have h := atom_mem (Finsupp.mem_support_iff.mpr hh)
  have eqn : n = carrierScale (partialPoly s) * j := by omega
  have hp : 0 < carrierScale (partialPoly s) := by unfold carrierScale; positivity
  have hj : j ≠ 0 := by rintro rfl; simp [eqn] at hn
  have hj' : (1:ℤ) ≤ |j| := by have := abs_pos.mpr hj; omega
  rw [eqn,abs_mul,abs_of_pos hp] at hcut
  have hlow := mul_le_mul_of_nonneg_left hj' hp.le
  rw [mul_one] at hlow
  have hg := offset_gap (partialPoly s)
  unfold cutoff at hcut
  rw [scale_eq] at hp hlow hcut
  omega

theorem square_succ_stable (s : ℕ) {n : ℤ} (hn : n ≠ 0) (hc : |n| ≤ (cutoff s : ℤ)) :
    (square (s+1)).coeff n = (square s).coeff n := by
  have hz (j : ℤ) (hh : j ≤ (cutoff s:ℤ)) : (mixed s).coeff j = 0 := by
    by_contra hne
    exact hh.not_gt (mixed_high s (Finsupp.mem_support_iff.mpr hne))
  obtain ⟨hl,hu⟩ := abs_le.mp hc
  simp only [expand_square, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, LaurentPolynomial.invert_apply,
    termSquare_low s hn hc, hz n hu, hz (-n) (by omega), add_zero]

theorem square_stable {s t : ℕ} (hst : s ≤ t) {n : ℤ} (hn : n ≠ 0) (hc : |n| ≤ (cutoff s : ℤ)) :
    (square t).coeff n = (square s).coeff n := by
  induction t,hst using Nat.le_induction with
  | base => rfl
  | succ t ht ih =>
    rw [square_succ_stable t hn (hc.trans (by exact_mod_cast cutoff_strict.monotone ht)), ih]

end Holland.Counterexample.ACSequence
