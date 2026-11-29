-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Holland.Counterexample.SmallAnalyticBlocks
public import Holland.Counterexample.AnalyticCarrier
import Mathlib.Tactic

/-! # A separated increment of the absolutely continuous analytic square

Modulating each new summand by half the dilation leaves its square unchanged.
This locates the mixed products strictly between the consecutive dilated
frequencies, so they occupy exactly the corresponding dyadic block.
-/

@[expose] public noncomputable section

namespace Holland.Counterexample.AnalyticFactor

open MeasureTheory

abbrev atom (k : ℤ) (v : ℝ) : Spectrum := AddMonoidAlgebra.single k v

theorem invert_atom (k : ℤ) (v : ℝ) :
    LaurentPolynomial.invert (atom k v) = atom (-k) v :=
  AddMonoidAlgebra.domCongr_single (R := ℝ) (AddEquiv.neg ℤ) k v

theorem mass_mul (a b : Spectrum) : spectrumMass (a*b) = spectrumMass a * spectrumMass b := by
  apply Complex.ofReal_inj.mp
  change ((spectrumMass (a*b) : ℝ) : ℂ) = _
  rw [Complex.ofReal_mul]
  simpa only [spectrumMass, ← Laurent.eval_at_zero, Laurent.eval_mul]

theorem mass_invert (a : Spectrum) : spectrumMass (LaurentPolynomial.invert a) = spectrumMass a := by
  apply Complex.ofReal_inj.mp
  simp only [spectrumMass, ← Laurent.eval_at_zero, Laurent.eval_invert]
  rw [Laurent.eval_at_zero, Complex.conj_ofReal]

theorem mass_atom (k : ℤ) (v : ℝ) : spectrumMass (atom k v) = v := by
  apply Complex.ofReal_inj.mp
  simp only [spectrumMass, ← Laurent.eval_at_zero, atom, Laurent.eval_single, fourier_eval_zero, mul_one]

theorem coeffNonnegative_atom (k : ℤ) {v : ℝ} (hv : 0 ≤ v) : Laurent.CoeffNonneg (atom k v) := by
  intro n
  simp only [atom, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split <;> positivity

theorem coeffNonnegative_invert {a : Spectrum} (ha : Laurent.CoeffNonneg a) :
    Laurent.CoeffNonneg (LaurentPolynomial.invert a) := by
  intro n
  rw [LaurentPolynomial.invert_apply]
  exact ha _

theorem coeffNonnegative_dilate {a : Spectrum} (ha : Laurent.CoeffNonneg a) (l : ℤ) :
    Laurent.CoeffNonneg (dilate l a) := by
  intro n
  have hh := coeff_mul_dilate (1 : Spectrum) a l n
  rw [one_mul] at hh
  rw [hh]
  have hone : Laurent.CoeffNonneg (1 : Spectrum) := Construction.coeff_nonneg_density 0
  exact Finset.sum_nonneg fun j _ => mul_nonneg (hone _) (ha _)

def carrierExponent (a : Spectrum) : ℕ := degreeBound a + 1
def carrierOffset (a : Spectrum) : ℤ := 2^(degreeBound a)
def carrierScale (a : Spectrum) : ℤ := 2^(carrierExponent a)

theorem offset_gap (a : Spectrum) : (degreeBound a : ℤ) < carrierOffset a := by
  unfold carrierOffset
  exact_mod_cast (Nat.lt_two_pow_self (n := degreeBound a))

theorem scale_eq (a : Spectrum) : carrierScale a = 2*carrierOffset a := by
  simp only [carrierScale, carrierExponent, carrierOffset, pow_succ, mul_comm]

def increment (a b : Spectrum) (v : ℝ) : Spectrum :=
  atom (carrierOffset a) v * dilate (carrierScale a) b

def shiftedOld (a : Spectrum) (v : ℝ) : Spectrum :=
  LaurentPolynomial.invert a * atom (carrierOffset a) v

theorem shiftedOld_bounds {a : Spectrum} (ha : Analytic a) (v : ℝ) (n : ℤ)
    (hn : n ∈ (shiftedOld a v).coeff.support) : 0 ≤ n ∧ n < carrierScale a := by
  have hc : (shiftedOld a v).coeff n = a.coeff (carrierOffset a - n) * v := by
    simp only [shiftedOld, atom, AddMonoidAlgebra.coeff_mul_single_apply, LaurentPolynomial.invert_apply]
    congr 2 <;> omega
  have hz := Finsupp.mem_support_iff.mp hn
  rw [hc] at hz
  have hm := Finsupp.mem_support_iff.mpr (left_ne_zero_of_mul hz)
  have hh := ha _ hm
  have hu := (le_abs_self _).trans (within_degreeBound a _ hm)
  rw [scale_eq]
  have := offset_gap a
  have : 0 < carrierOffset a := by unfold carrierOffset; positivity
  omega

theorem mixed_eq (a b : Spectrum) (v : ℝ) :
    increment a b v * LaurentPolynomial.invert a = shiftedOld a v * dilate (carrierScale a) b := by
  unfold increment shiftedOld
  ring

theorem increment_square (a b : Spectrum) (v : ℝ) :
    Laurent.autocorrelation (increment a b v) =
      atom 0 (v^2) * dilate (carrierScale a) (Laurent.autocorrelation b) := by
  rw [increment, autocorrelation_mul_dilate, Laurent.autocorrelation, invert_atom]
  simp only [atom, AddMonoidAlgebra.single_mul_single, add_neg_cancel, pow_two]

theorem atom_mem {k n : ℤ} {v : ℝ} (h : n ∈ (atom k v).coeff.support) : k = n := by
  by_contra hne
  apply Finsupp.mem_support_iff.mp h
  simp only [atom, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_right hne]

theorem increment_high {a b : Spectrum} {v : ℝ} (hb : ∀ n ∈ b.coeff.support, 0 < n)
    (n : ℤ) (hn : n ∈ (increment a b v).coeff.support) : (degreeBound a : ℤ) < n := by
  by_contra! hc
  apply Finsupp.mem_support_iff.mp hn
  rw [increment, coeff_mul_dilate]
  apply Finset.sum_eq_zero
  intro j hj
  apply mul_eq_zero_of_left
  by_contra hne
  have he := atom_mem (Finsupp.mem_support_iff.mpr hne)
  have hl : 0 < carrierScale a := by unfold carrierScale; positivity
  have hpos := mul_pos hl (hb j hj)
  have := offset_gap a
  omega

theorem mixed_positive {a b : Spectrum} (ha : Analytic a) (hb : ∀ n ∈ b.coeff.support, 0 < n)
    (v : ℝ) (n : ℤ) (hn : n ∈ (increment a b v * LaurentPolynomial.invert a).coeff.support) :
    0 < n := by
  by_contra! hc
  apply Finsupp.mem_support_iff.mp hn
  rw [mixed_eq, coeff_mul_dilate]
  apply Finset.sum_eq_zero
  intro j hj
  apply mul_eq_zero_of_left
  by_contra hm
  have hlow := (shiftedOld_bounds ha v _ (Finsupp.mem_support_iff.mpr hm)).1
  have := mul_pos (by unfold carrierScale; positivity : 0 < carrierScale a) (hb j hj)
  omega

theorem increment_square_blocks (a b : Spectrum) (v : ℝ) {k : ℕ} (h : ∀ j,
    spectrumBlockSum (Laurent.autocorrelation b) j ≤ 1) :
    spectrumBlockSum (Laurent.autocorrelation (increment a b v)) k ≤ v^2 := by
  rw [increment_square]
  have h0 (i : ℤ) (hi : i ∈ (atom 0 (v^2)).coeff.support) :
      0 ≤ i ∧ i < (2:ℤ)^carrierExponent a := by
    rw [← atom_mem hi]
    exact ⟨le_rfl, by positivity⟩
  by_cases he : carrierExponent a ≤ k
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le he
    rw [carrierScale, translated_blocks _ _ _ _ h0, mass_atom]
    exact mul_le_of_le_one_right (sq_nonneg _) (h j)
  · rw [carrierScale, translated_low_blocks _ _ (by omega) h0 (fun i hi => Or.inl (atom_mem hi).symm)]
    exact sq_nonneg _

theorem mixed_blocks {a b : Spectrum} (ha : Analytic a) (hp : Laurent.CoeffNonneg a)
    (hb : ∀ n ∈ b.coeff.support, 0 < n) {η v : ℝ} (hv : 0 ≤ v) (hη : 0 ≤ η)
    (h : ∀ j, spectrumBlockSum b j ≤ η) (k : ℕ) :
    spectrumBlockSum (increment a b v * LaurentPolynomial.invert a) k ≤ spectrumMass a * v * η := by
  rw [mixed_eq]
  have h0 := shiftedOld_bounds ha v
  have hm : 0 ≤ spectrumMass a := Finset.sum_nonneg fun i _ => hp i
  by_cases he : carrierExponent a ≤ k
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le he
    rw [carrierScale, translated_blocks _ _ _ _ h0, shiftedOld, mass_mul, mass_invert, mass_atom]
    exact mul_le_mul_of_nonneg_left (h j) (mul_nonneg hm hv)
  · have hb0 : b.coeff 0 = 0 := by
      by_contra hn
      exact (lt_irrefl (0:ℤ)) (hb 0 (Finsupp.mem_support_iff.mpr hn))
    rw [carrierScale, translated_low_blocks _ _ (by omega) h0 (fun _ _ => Or.inr hb0)]
    positivity

end Holland.Counterexample.AnalyticFactor
