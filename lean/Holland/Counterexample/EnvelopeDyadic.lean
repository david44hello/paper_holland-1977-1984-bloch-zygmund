-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Holland.Counterexample.DyadicProduct
public import Holland.Counterexample.EnvelopeFactor
import all Holland.Counterexample.DyadicProduct
import Mathlib.Tactic

/-! # One lacunary square under a prescribed dyadic envelope

The translation and block-sum lemmas from `DyadicProduct` depend only on the
frequencies. Here the diagonal is normalized by the sum of squared amplitudes.
A fresh block with top index j receives the row with lower indices i < j.
-/

@[expose] public noncomputable section

namespace Holland.Counterexample.EnvelopeDyadic

open EnvelopeFactor

variable {p : Spectrum} {a b : ℕ → ℝ} {D : ℤ} {ell R : ℕ}

private theorem pair_sum (hw : Within p D) (hscale : 8*(D+1) < (2:ℤ)^ell)
    (a : ℕ → ℝ) (k j i : ℕ) :
    spectrumBlockSum (p * AddMonoidAlgebra.single
      ((2:ℤ)^ell * ((frequency j : ℤ) - frequency i)) (a j * a i)) k =
      (if i = j then spectrumBlockSum p k * a j ^ 2 else 0) +
      (if i < j ∧ k = squareBlock ell j then spectrumMass p * (a j * a i) else 0) := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hm (h : ℤ) (hh : h ∈ p.coeff.support) :=
      translated_lag_in_dyadicBlock hij hscale (hw h hh)
    by_cases hk : k = squareBlock ell j
    · subst k
      simpa [hij.ne, hij] using blockSum_shift_full (a j * a i) hm
    · simpa [hij.ne, hk] using blockSum_shift_empty (p := p) (k := k) (a j * a i)
        (fun h hh hb => hk (block_unique hb (hm h hh)))
  · rw [sub_self, mul_zero, blockSum_shift_zero]
    simp [pow_two]
  · have hn (h : ℤ) (hh : h ∈ p.coeff.support) :=
      translated_negative_lag hji hscale (hw h hh)
    simpa [hji.ne', hji.not_gt] using blockSum_shift_empty (p := p) (k := k) (a j * a i)
      (v := (2:ℤ)^ell * ((frequency j : ℤ) - frequency i))
      (fun h hh hb => (hn h hh).not_ge ((by positivity : (0:ℤ) ≤ 2^k).trans hb.1))

/-- Every old digit survives, including the constant digit. -/
theorem coeff_squareProduct_old (hw : Within p D) (hscale : 8*(D+1) < (2:ℤ)^ell)
    (hnorm : (∑ i ∈ Finset.range R, a i ^ 2) = 1) {h : ℤ} (hh : |h| ≤ D) :
    (p * dilate ((2:ℤ)^ell) (square R a)).coeff h = p.coeff h := by
  have hL : (0:ℤ) < 2^ell := by positivity
  simpa only [mul_zero, zero_add, square_coeff_zero, hnorm, mul_one] using
    coeff_at_translate (square R a) hw hL (by omega) 0 h hh

/-- The individual digit on a positive lag is the old digit times the pair weight. -/
theorem coeff_squareProduct_lag (hw : Within p D) (hscale : 8*(D+1) < (2:ℤ)^ell)
    {i j : ℕ} (hij : i < j) (hj : j < R) {h : ℤ} (hh : |h| ≤ D) :
    (p * dilate ((2:ℤ)^ell) (square R a)).coeff
      ((2:ℤ)^ell * ((frequency j : ℤ) - frequency i) + h) = p.coeff h * (a j * a i) := by
  have hL : (0:ℤ) < 2^ell := by positivity
  rw [coeff_at_translate _ hw hL (by omega) _ _ hh, coeff_square_lag a hij hj]

/-- The block formula for an arbitrary normalized square. -/
theorem spectrumBlockSum_squareProduct (hw : Within p D) (hscale : 8*(D+1) < (2:ℤ)^ell)
    (hnorm : (∑ i ∈ Finset.range R, a i ^ 2) = 1) (k : ℕ) :
    spectrumBlockSum (p * dilate ((2:ℤ)^ell) (square R a)) k = spectrumBlockSum p k +
      ∑ j ∈ Finset.range R, if k = squareBlock ell j then
        spectrumMass p * (a j * ∑ i ∈ Finset.range j, a i) else 0 := by
  classical
  rw [square_eq_sum]
  conv_lhs =>
    simp only [map_sum, Finset.mul_sum, dilate_single, blockSum_sum, pair_sum hw hscale a,
      Finset.sum_add_distrib]
  congr 1
  · calc
      _ = spectrumBlockSum p k * (∑ j ∈ Finset.range R, a j ^ 2) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        simp only [Finset.sum_ite_eq', hj, ite_true]
      _ = _ := by rw [hnorm, mul_one]
  · apply Finset.sum_congr rfl
    intro j hj
    by_cases hk : k = squareBlock ell j
    · have he (i : ℕ) : (i < j ∧ k = squareBlock ell j) ↔ i < j :=
        ⟨And.left, fun h => ⟨h,hk⟩⟩
      simp only [he, ite_eq_left hk]
      rw [← Finset.sum_filter]
      have hf : (Finset.range R).filter (fun i => i < j) = Finset.range j := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_range]
        have := Finset.mem_range.mp hj
        omega
      rw [hf, Finset.mul_sum, Finset.mul_sum]
    · simp [hk]

theorem spectrumBlockSum_squareProduct_fresh (hw : Within p D) (hscale : 8*(D+1) < (2:ℤ)^ell)
    (hnorm : (∑ i ∈ Finset.range R, a i ^ 2) = 1) {j : ℕ} (hj : j < R) :
    spectrumBlockSum (p * dilate ((2:ℤ)^ell) (square R a)) (squareBlock ell j) =
      spectrumMass p * (a j * ∑ i ∈ Finset.range j, a i) := by
  have hL : (0:ℤ) < 2^ell := by positivity
  have hbase : (2:ℤ)^ell ≤ 2^(squareBlock ell j) :=
    pow_le_pow_right₀ (by decide) (by unfold squareBlock; omega)
  have hi (v : ℕ) : squareBlock ell j = squareBlock ell v ↔ v = j := by
    unfold squareBlock
    omega
  rw [spectrumBlockSum_squareProduct hw hscale hnorm,
    spectrumBlockSum_eq_zero_of_within hw (by omega : D < (2:ℤ)^(squareBlock ell j)), zero_add]
  simp only [hi, Finset.sum_ite_eq', Finset.mem_range.mpr hj, ite_true]

/-- The occupied fresh rows have positive mass if the old mass is positive. -/
theorem spectrumBlockSum_squareProduct_fresh_pos (hw : Within p D) (hscale : 8*(D+1) < (2:ℤ)^ell)
    (hnorm : (∑ i ∈ Finset.range R, a i ^ 2) = 1) (ha : ∀ i < R, 0 < a i)
    (hm : 0 < spectrumMass p) {j : ℕ} (hj₀ : 0 < j) (hj : j < R) :
    0 < spectrumBlockSum (p * dilate ((2:ℤ)^ell) (square R a)) (squareBlock ell j) := by
  rw [spectrumBlockSum_squareProduct_fresh hw hscale hnorm hj]
  apply mul_pos hm (mul_pos (ha j hj) ?_)
  exact Finset.sum_pos (fun i hi => ha i ((Finset.mem_range.mp hi).trans hj))
    ⟨0, Finset.mem_range.mpr hj₀⟩

theorem spectrumBlockSum_squareProduct_other (hw : Within p D) (hscale : 8*(D+1) < (2:ℤ)^ell)
    (hnorm : (∑ i ∈ Finset.range R, a i ^ 2) = 1) {k : ℕ}
    (hk : ∀ j, 0 < j → j < R → k ≠ squareBlock ell j) :
    spectrumBlockSum (p * dilate ((2:ℤ)^ell) (square R a)) k = spectrumBlockSum p k := by
  rw [spectrumBlockSum_squareProduct hw hscale hnorm]
  suffices h : (∑ j ∈ Finset.range R, if k = squareBlock ell j then
      spectrumMass p * (a j * ∑ i ∈ Finset.range j, a i) else 0) = 0 by rw [h, add_zero]
  apply Finset.sum_eq_zero
  intro j hj
  rcases j with _ | j
  · simp
  · exact ite_eq_right (hk _ (Nat.succ_pos _) (Finset.mem_range.mp hj))

theorem spectrumBlockSum_squareProduct_empty (hw : Within p D) (hscale : 8*(D+1) < (2:ℤ)^ell)
    (hnorm : (∑ i ∈ Finset.range R, a i ^ 2) = 1) {k : ℕ} (hcut : D < (2:ℤ)^k)
    (hk : ∀ j, 0 < j → j < R → k ≠ squareBlock ell j) :
    spectrumBlockSum (p * dilate ((2:ℤ)^ell) (square R a)) k = 0 :=
  (spectrumBlockSum_squareProduct_other hw hscale hnorm hk).trans
    (spectrumBlockSum_eq_zero_of_within hw hcut)

theorem coeffNonneg_squareProduct (hp : Laurent.CoeffNonneg p) (ha : ∀ i, 0 ≤ a i)
    (ell R : ℕ) : Laurent.CoeffNonneg (p * dilate ((2:ℤ)^ell) (square R a)) := by
  intro n
  rw [coeff_mul_dilate]
  exact Finset.sum_nonneg fun s _ => mul_nonneg (hp _) (square_coeff_nonneg R a ha s)

/-- One induction step preserves the envelope on every positive block. -/
theorem spectrumBlockSum_squareProduct_le (hw : Within p D) (hscale : 8*(D+1) < (2:ℤ)^ell)
    (hnorm : (∑ i ∈ Finset.range R, a i ^ 2) = 1)
    (hold : ∀ k, spectrumBlockSum p k ≤ b k)
    (hfresh : ∀ j, 0 < j → j < R →
      spectrumMass p * a j * (∑ i ∈ Finset.range j, a i) ≤ b (squareBlock ell j)) (k : ℕ) :
    spectrumBlockSum (p * dilate ((2:ℤ)^ell) (square R a)) k ≤ b k := by
  by_cases ha : ∃ j, 0 < j ∧ j < R ∧ k = squareBlock ell j
  · obtain ⟨j,hj₀,hj,rfl⟩ := ha
    rw [spectrumBlockSum_squareProduct_fresh hw hscale hnorm hj, ← mul_assoc]
    exact hfresh j hj₀ hj
  · rw [spectrumBlockSum_squareProduct_other hw hscale hnorm
      (fun j hj₀ hj he => ha ⟨j,hj₀,hj,he⟩)]
    exact hold k

/-- The sampled row is bounded at the next dyadic index. Antitonicity
gives the bound at the block occupied by the lag. -/
theorem spectrumBlockSum_sampledFactor_le (hw : Within p D) (hscale : 8*(D+1) < (2:ℤ)^ell)
    (hp : Laurent.CoeffNonneg p) (hb : ∀ k, 0 < b k) (hmono : Antitone b) (hR : 0 < R)
    (hH : 2*spectrumMass p ≤ EnvelopeFactor.mass (sample b ell) R)
    (hold : ∀ k, spectrumBlockSum p k ≤ b k) (k : ℕ) :
    spectrumBlockSum (p * dilate ((2:ℤ)^ell) (factor (sample b ell) R)) k ≤ b k := by
  have hu (j : ℕ) : 0 < sample b ell j := hb _
  have hm : 0 ≤ spectrumMass p := Finset.sum_nonneg fun h _ => hp h
  change spectrumBlockSum (p * dilate ((2:ℤ)^ell) (square R (weight (sample b ell) R))) k ≤ b k
  apply spectrumBlockSum_squareProduct_le hw hscale (weight_sq_sum hu hR) hold _ k
  intro j _ _
  rw [mul_assoc]
  exact (sample_scaled_row_le hb ell hR hm hH j).trans
    (hmono (show squareBlock ell j ≤ ell + 4*(j+1) by unfold squareBlock; omega))

end Holland.Counterexample.EnvelopeDyadic
