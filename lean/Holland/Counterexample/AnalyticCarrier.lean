-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Holland.Counterexample.DyadicProduct
import Mathlib.Tactic

/-! # Dyadic block sums after dilation and a frequency shift

A shift from zero through one less than the dilation factor preserves the dyadic
block of each dilated nonzero digit after the block index is adjusted.
-/

@[expose] public noncomputable section

namespace Holland.Counterexample.AnalyticFactor

private theorem scale_le {l a n h : ℤ} (hl : 0 < l) (hh : 0 ≤ h) (hmax : h < l) :
    l*a ≤ l*n+h ↔ a ≤ n := by
  constructor
  · intro ha
    by_contra! he
    have := mul_le_mul_of_nonneg_left (show n+1 ≤ a by omega) hl.le
    rw [mul_add, mul_one] at this
    omega
  · intro ha
    exact (mul_le_mul_of_nonneg_left ha hl.le).trans (by omega)

theorem row_translated_iff {e j : ℕ} {n h : ℤ} (hh : 0 ≤ h) (hmax : h < (2:ℤ)^e) :
    InDyadicBlock (e+j) ((2:ℤ)^e*n+h) ↔ InDyadicBlock j n := by
  have hl : (0:ℤ) < 2^e := by positivity
  unfold InDyadicBlock
  rw [show e+j+1 = e+(j+1) by omega, pow_add, pow_add, scale_le hl hh hmax]
  exact and_congr_right fun _ => lt_iff_lt_of_le_iff_le (scale_le hl hh hmax)

private theorem block_on_support (b : Spectrum) (k : ℕ) :
    spectrumBlockSum b k =
      ∑ n ∈ b.coeff.support, if InDyadicBlock k n then b.coeff n else 0 := by
  have exp : b = ∑ n ∈ b.coeff.support, AddMonoidAlgebra.single n (b.coeff n) :=
    (AddMonoidAlgebra.sum_coeff_single b).symm
  conv_lhs => rw [exp, blockSum_sum]
  simp only [blockSum_single]

private theorem shifted_sum (a b : Spectrum) (l : ℤ) (k : ℕ) :
    spectrumBlockSum (a*dilate l b) k =
      ∑ n ∈ b.coeff.support, ∑ h ∈ a.coeff.support,
        if InDyadicBlock k (l*n+h) then a.coeff h * b.coeff n else 0 := by
  have exp : b = ∑ n ∈ b.coeff.support, AddMonoidAlgebra.single n (b.coeff n) :=
    (AddMonoidAlgebra.sum_coeff_single b).symm
  conv_lhs => rw [exp]
  simp only [map_sum, dilate_single, Finset.mul_sum, blockSum_sum, blockSum_shift]

theorem translated_blocks (a b : Spectrum) (e j : ℕ)
    (ha : ∀ h ∈ a.coeff.support, 0 ≤ h ∧ h < (2:ℤ)^e) :
    spectrumBlockSum (a*dilate ((2:ℤ)^e) b) (e+j) =
      spectrumMass a * spectrumBlockSum b j := by
  rw [shifted_sum, block_on_support, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  by_cases hn : InDyadicBlock j n
  · rw [ite_eq_left hn, spectrumMass, Finset.sum_mul]
    exact Finset.sum_congr rfl fun h hh => ite_eq_left ((row_translated_iff (ha h hh).1 (ha h hh).2).2 hn)
  · rw [ite_eq_right hn, mul_zero]
    exact Finset.sum_eq_zero fun h hh => ite_eq_right (fun hm => hn
      ((row_translated_iff (ha h hh).1 (ha h hh).2).1 hm))

theorem translated_low_blocks (a b : Spectrum) {e k : ℕ} (hk : k < e)
    (ha : ∀ h ∈ a.coeff.support, 0 ≤ h ∧ h < (2:ℤ)^e)
    (hz : ∀ h ∈ a.coeff.support, h = 0 ∨ b.coeff 0 = 0) :
    spectrumBlockSum (a*dilate ((2:ℤ)^e) b) k = 0 := by
  rw [shifted_sum]
  apply Finset.sum_eq_zero
  intro n hn
  apply Finset.sum_eq_zero
  intro h hh
  apply ite_eq_right
  intro hm
  have h₀ := (ha h hh).1
  have h₁ := (ha h hh).2
  have hs : (2:ℤ)^(k+1) ≤ 2^e := pow_le_pow_right₀ (by decide) hk
  have hx := hm.2.trans_le hs
  have hlo := (by positivity : (0:ℤ) < 2^k).trans_le hm.1
  have hl : (0:ℤ) < 2^e := by positivity
  have hnlo : 0 ≤ n := (scale_le hl h₀ h₁).mp (by simpa using hlo.le)
  have hnhi : ¬ 1 ≤ n := fun H => hx.not_ge (by simpa using (scale_le hl h₀ h₁).mpr H)
  have hnzero : n = 0 := by omega
  subst n
  rcases hz h hh with rfl | hzero
  · simp at hlo
  · exact Finsupp.mem_support_iff.mp hn hzero

end Holland.Counterexample.AnalyticFactor
