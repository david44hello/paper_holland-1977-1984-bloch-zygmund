-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Holland.Counterexample.Laurent
public import Holland.Counterexample.Dilation
import Mathlib.Tactic

/-! # Positive dyadic blocks of one lacunary product step

A monomial at a positive lag translates the whole old support into a single
block. The diagonal retains the old block sum, and negative lags contribute
nothing to positive blocks. Summing these three cases gives the recursion.
-/

@[expose] public noncomputable section

namespace Holland.Counterexample

/-- Sum of the real Fourier digits in a positive dyadic block. -/
def spectrumBlockSum (p : Spectrum) (k : ℕ) : ℝ :=
  ∑ n ∈ dyadicBlock k, p.coeff (n : ℤ)

/-- Total of the digits on both sides of zero, including the constant digit. -/
def spectrumMass (p : Spectrum) : ℝ := ∑ h ∈ p.coeff.support, p.coeff h

def squareBlock (ell j : ℕ) : ℕ := ell + (4*j + 3)

/-- Signed-frequency test for membership in a positive dyadic block. -/
abbrev InDyadicBlock (k : ℕ) (x : ℤ) : Prop := (2 : ℤ)^k ≤ x ∧ x < (2 : ℤ)^(k+1)

theorem mem_dyadicBlock_iff_int (k n : ℕ) :
    n ∈ dyadicBlock k ↔ InDyadicBlock k (n : ℤ) := by
  rw [dyadicBlock, Finset.mem_Ico]
  constructor <;> intro ⟨ha,hb⟩ <;> constructor <;> assumption_mod_cast

theorem block_unique {k b : ℕ} {x : ℤ} (hk : InDyadicBlock k x)
    (hb : InDyadicBlock b x) : k = b := by
  have sep {a c : ℕ} (h : a < c) : (2 : ℤ)^(a+1) ≤ 2^c :=
    pow_le_pow_right₀ (by decide) h
  rcases lt_trichotomy k b with h | h | h
  · exact False.elim ((hk.2.trans_le ((sep h).trans hb.1)).false)
  · exact h
  · exact False.elim ((hb.2.trans_le ((sep h).trans hk.1)).false)

/-- Every shift of a positive lag by an old digit stays in its assigned block. -/
theorem translated_lag_in_dyadicBlock {ell i j : ℕ} {h D : ℤ} (hij : i < j)
    (hscale : 8*(D+1) < (2 : ℤ)^ell) (hh : |h| ≤ D) :
    InDyadicBlock (squareBlock ell j)
      ((2 : ℤ)^ell * ((frequency j : ℤ) - frequency i) + h) := by
  obtain ⟨lo, hi⟩ := lag_bounds hij
  have hfreq := frequency_strictMono hij
  have a : (2 : ℤ)^(4*j+3) + frequency i < frequency j := by
    exact_mod_cast (show 2^(4*j+3) + frequency i < frequency j by omega)
  have b : (frequency j : ℤ) < (2 : ℤ)^(4*j+4) + frequency i := by
    exact_mod_cast (show frequency j < 2^(4*j+4) + frequency i by omega)
  have hL : (0 : ℤ) < 2^ell := by positivity
  obtain ⟨hm,hp⟩ := abs_le.mp hh
  have low := mul_le_mul_of_nonneg_left
    (show (2 : ℤ)^(4*j+3) + 1 ≤ (frequency j : ℤ) - frequency i by omega) hL.le
  have high := mul_le_mul_of_nonneg_left
    (show (frequency j : ℤ) - frequency i ≤ (2 : ℤ)^(4*j+4) - 1 by omega) hL.le
  constructor
  · rw [squareBlock, pow_add]
    linarith
  · rw [show squareBlock ell j + 1 = ell + (4*j+4) by unfold squareBlock; omega, pow_add]
    linarith

private theorem translated_negative_lag {ell i j : ℕ} {h D : ℤ} (hji : j < i)
    (hscale : 8*(D+1) < (2 : ℤ)^ell) (hh : |h| ≤ D) :
    (2 : ℤ)^ell * ((frequency j : ℤ) - frequency i) + h < 0 := by
  have hfreq := frequency_strictMono hji
  have hL : (0 : ℤ) < 2^ell := by positivity
  have hz := mul_le_mul_of_nonneg_left
    (show (frequency j : ℤ) - frequency i ≤ -1 by omega) hL.le
  have := (abs_le.mp hh).2
  linarith

theorem coeff_squareProduct_old {p : Spectrum} {D h : ℤ} {ell R : ℕ}
    (hw : Within p D) (hscale : 8*(D+1) < (2 : ℤ)^ell) (hR : 0 < R) (hh : |h| ≤ D) :
    (p * dilate ((2 : ℤ)^ell) (lacunarySquare R)).coeff h = p.coeff h := by
  have hL : (0 : ℤ) < 2^ell := by positivity
  simpa only [mul_zero, zero_add, coeff_zero_lacunarySquare hR, mul_one] using
    coeff_at_translate (lacunarySquare R) hw hL (by omega) 0 h hh

/-- Classification of each occupied positive frequency above the previous radius. -/
theorem mem_block_of_squareProduct_coeff_ne_zero {p : Spectrum} {D : ℤ} {ell R n : ℕ}
    (hw : Within p D) (hscale : 8*(D+1) < (2 : ℤ)^ell) (hn : D < (n : ℤ))
    (hc : (p * dilate ((2 : ℤ)^ell) (lacunarySquare R)).coeff (n : ℤ) ≠ 0) :
    ∃ i j : ℕ, i < j ∧ j < R ∧ ∃ h ∈ p.coeff.support,
      (n : ℤ) = (2 : ℤ)^ell * ((frequency j : ℤ) - frequency i) + h ∧
        n ∈ dyadicBlock (squareBlock ell j) := by
  classical
  rw [coeff_mul_dilate] at hc
  obtain ⟨s, hs, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
  have hmem := Finsupp.mem_support_iff.mpr (left_ne_zero_of_mul ht)
  have hb := hw _ hmem
  have hs' : (lacunarySquare R).coeff s ≠ 0 := Finsupp.mem_support_iff.mp hs
  rw [coeff_lacunarySquare] at hs'
  obtain ⟨j,hj,hrow⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs'
  obtain ⟨i,_,hpair⟩ := Finset.exists_ne_zero_of_sum_ne_zero hrow
  have he : (frequency j : ℤ) - frequency i = s := by
    by_contra h
    simp [h] at hpair
  have hpos : 0 < s := by
    by_contra! hnpos
    have hz := mul_nonpos_of_nonneg_of_nonpos (show (0 : ℤ) ≤ 2^ell by positivity) hnpos
    have := (abs_le.mp hb).2
    omega
  have hij := frequency_strictMono.lt_iff_lt.mp (show frequency i < frequency j by omega)
  refine ⟨i,j,hij,Finset.mem_range.mp hj,_,hmem,?_,?_⟩
  · rw [he]
    omega
  · apply (mem_dyadicBlock_iff_int _ _).mpr
    have h := translated_lag_in_dyadicBlock hij hscale hb
    rwa [he, show (2 : ℤ)^ell*s + ((n : ℤ) - 2^ell*s) = n by omega] at h

theorem blockSum_sum {ι : Type*} (s : Finset ι) (f : ι → Spectrum) (k : ℕ) :
    spectrumBlockSum (∑ i ∈ s, f i) k = ∑ i ∈ s, spectrumBlockSum (f i) k := by
  simp only [spectrumBlockSum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  rw [Finset.sum_comm]

theorem blockSum_single (v : ℤ) (a : ℝ) (k : ℕ) :
    spectrumBlockSum (AddMonoidAlgebra.single v a) k = if InDyadicBlock k v then a else 0 := by
  by_cases hv : 0 ≤ v
  · lift v to ℕ using hv with n
    simp only [spectrumBlockSum, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
      Nat.cast_inj, Finset.sum_ite_eq, mem_dyadicBlock_iff_int]
  · have hz (n : ℕ) : v ≠ (n : ℤ) := by omega
    have hm : ¬ InDyadicBlock k v := fun h => hv ((by positivity : (0 : ℤ) ≤ 2^k).trans h.1)
    simp only [spectrumBlockSum, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
      hz, hm, ↓reduceIte, Finset.sum_const_zero]

theorem blockSum_shift (p : Spectrum) (v : ℤ) (a : ℝ) (k : ℕ) :
    spectrumBlockSum (p * AddMonoidAlgebra.single v a) k =
      ∑ h ∈ p.coeff.support, if InDyadicBlock k (v+h) then p.coeff h * a else 0 := by
  classical
  have ex : p = ∑ h ∈ p.coeff.support, AddMonoidAlgebra.single h (p.coeff h) :=
    (AddMonoidAlgebra.sum_coeff_single p).symm
  conv_lhs => rw [ex, Finset.sum_mul, blockSum_sum]
  simp only [AddMonoidAlgebra.single_mul_single, blockSum_single, add_comm]

theorem blockSum_shift_full {p : Spectrum} {v : ℤ} {k : ℕ} (a : ℝ)
    (hf : ∀ h ∈ p.coeff.support, InDyadicBlock k (v+h)) :
    spectrumBlockSum (p * AddMonoidAlgebra.single v a) k = spectrumMass p * a := by
  rw [blockSum_shift, spectrumMass, Finset.sum_mul]
  exact Finset.sum_congr rfl fun h hh => ite_eq_left (hf h hh)

theorem blockSum_shift_empty {p : Spectrum} {v : ℤ} {k : ℕ} (a : ℝ)
    (hf : ∀ h ∈ p.coeff.support, ¬ InDyadicBlock k (v+h)) :
    spectrumBlockSum (p * AddMonoidAlgebra.single v a) k = 0 := by
  rw [blockSum_shift]
  exact Finset.sum_eq_zero fun h hh => ite_eq_right (hf h hh)

private theorem blockSum_shift_zero (p : Spectrum) (a : ℝ) (k : ℕ) :
    spectrumBlockSum (p * AddMonoidAlgebra.single 0 a) k = spectrumBlockSum p k * a := by
  simp only [spectrumBlockSum, AddMonoidAlgebra.coeff_mul_single_zero, Finset.sum_mul]

private theorem pair_block {p : Spectrum} {D : ℤ} {ell : ℕ} (hw : Within p D)
    (hscale : 8*(D+1) < (2 : ℤ)^ell) (R k j i : ℕ) :
    spectrumBlockSum (p * AddMonoidAlgebra.single
      ((2 : ℤ)^ell * ((frequency j : ℤ) - frequency i)) (amplitude R j * amplitude R i)) k =
      (if i = j then spectrumBlockSum p k * amplitude R j ^ 2 else 0) +
      (if i < j ∧ k = squareBlock ell j then spectrumMass p * (amplitude R j * amplitude R i)
        else 0) := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hm (h : ℤ) (hh : h ∈ p.coeff.support) :=
      translated_lag_in_dyadicBlock hij hscale (hw h hh)
    by_cases hk : k = squareBlock ell j
    · subst k
      simpa [hij.ne, hij] using blockSum_shift_full (amplitude R j * amplitude R i) hm
    · simpa [hij.ne, hk] using
        blockSum_shift_empty (p := p) (k := k) (amplitude R j * amplitude R i)
          (fun h hh hb => hk (block_unique hb (hm h hh)))
  · rw [sub_self, mul_zero, blockSum_shift_zero]
    simp [pow_two]
  · have hn (h : ℤ) (hh : h ∈ p.coeff.support) :=
      translated_negative_lag hji hscale (hw h hh)
    simpa [hji.ne', hji.not_gt] using
      blockSum_shift_empty (p := p) (k := k) (amplitude R j * amplitude R i)
        (v := (2 : ℤ)^ell * ((frequency j : ℤ) - frequency i))
        (fun h hh hb => (hn h hh).not_ge ((by positivity : (0 : ℤ) ≤ 2^k).trans hb.1))

/-- Block recursion for one multiplication, valid also for signed old digits. -/
theorem spectrumBlockSum_squareProduct {p : Spectrum} {D : ℤ} {ell R : ℕ} (hw : Within p D)
    (hscale : 8*(D+1) < (2 : ℤ)^ell) (hR : 0 < R) (k : ℕ) :
    spectrumBlockSum (p * dilate ((2 : ℤ)^ell) (lacunarySquare R)) k = spectrumBlockSum p k +
      ∑ j ∈ Finset.range R, if k = squareBlock ell j then
        spectrumMass p * (amplitude R j * ∑ i ∈ Finset.range j, amplitude R i) else 0 := by
  classical
  rw [lacunarySquare_eq_sum]
  conv_lhs =>
    simp only [map_sum, Finset.mul_sum, dilate_single, blockSum_sum, pair_block hw hscale,
      Finset.sum_add_distrib]
  congr 1
  · calc
      _ = spectrumBlockSum p k * (∑ j ∈ Finset.range R, amplitude R j ^ 2) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        simp only [Finset.sum_ite_eq', hj, ite_true]
      _ = _ := by rw [amplitude_sq_sum hR, mul_one]
  · apply Finset.sum_congr rfl
    intro j hj
    by_cases hk : k = squareBlock ell j
    · have he (i : ℕ) : (i < j ∧ k = squareBlock ell j) ↔ i < j :=
        ⟨And.left, fun h => ⟨h, hk⟩⟩
      simp only [he, ite_eq_left hk]
      rw [← Finset.sum_filter]
      have hf : (Finset.range R).filter (fun i => i < j) = Finset.range j := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_range]
        have := Finset.mem_range.mp hj
        omega
      rw [hf, Finset.mul_sum, Finset.mul_sum]
    · simp [hk]

theorem coeffNonneg_squareProduct {p : Spectrum} (hp : Laurent.CoeffNonneg p) (ell R : ℕ) :
    Laurent.CoeffNonneg (p * dilate ((2 : ℤ)^ell) (lacunarySquare R)) := by
  intro n
  rw [coeff_mul_dilate]
  exact Finset.sum_nonneg fun s _ => mul_nonneg (hp _) (coeffNonneg_lacunarySquare R s)

theorem spectrumBlockSum_eq_zero_of_within {p : Spectrum} {D : ℤ} {k : ℕ} (hw : Within p D)
    (hk : D < (2 : ℤ)^k) : spectrumBlockSum p k = 0 := by
  apply Finset.sum_eq_zero
  intro n hn
  apply within_coeff_eq_zero hw
  rw [abs_of_nonneg (Int.natCast_nonneg n)]
  exact hk.trans_le ((mem_dyadicBlock_iff_int k n).mp hn).1

/-- A fresh block contains one translated copy of all old digits for each lower index. -/
theorem spectrumBlockSum_squareProduct_fresh {p : Spectrum} {D : ℤ} {ell R j : ℕ}
    (hw : Within p D) (hscale : 8*(D+1) < (2 : ℤ)^ell) (hj : j < R) :
    spectrumBlockSum (p * dilate ((2 : ℤ)^ell) (lacunarySquare R)) (squareBlock ell j) =
      spectrumMass p * (amplitude R j * ∑ i ∈ Finset.range j, amplitude R i) := by
  have hL : (0 : ℤ) < 2^ell := by positivity
  have hbase : (2 : ℤ)^ell ≤ 2^(squareBlock ell j) :=
    pow_le_pow_right₀ (by decide) (by unfold squareBlock; omega)
  have hi (b : ℕ) : squareBlock ell j = squareBlock ell b ↔ b = j := by
    unfold squareBlock
    omega
  rw [spectrumBlockSum_squareProduct hw hscale (by omega),
    spectrumBlockSum_eq_zero_of_within hw (by omega : D < (2 : ℤ)^(squareBlock ell j)), zero_add]
  simp only [hi, Finset.sum_ite_eq', Finset.mem_range.mpr hj, ite_true]

theorem spectrumBlockSum_squareProduct_fresh_le {p : Spectrum} {D : ℤ} {ell R j : ℕ}
    (hp : Laurent.CoeffNonneg p) (hw : Within p D) (hscale : 8*(D+1) < (2 : ℤ)^ell)
    (hj : j < R) :
    spectrumBlockSum (p * dilate ((2 : ℤ)^ell) (lacunarySquare R)) (squareBlock ell j) ≤
      spectrumMass p * (2 / harmonicMass R) := by
  rw [spectrumBlockSum_squareProduct_fresh hw hscale hj]
  exact mul_le_mul_of_nonneg_left (amplitude_block_lt (by omega : 0 < R) j).le
    (Finset.sum_nonneg fun h _ => hp h)

/-- Every unassigned block retains its entire previous sum. -/
theorem spectrumBlockSum_squareProduct_other {p : Spectrum} {D : ℤ} {ell R k : ℕ}
    (hw : Within p D) (hscale : 8*(D+1) < (2 : ℤ)^ell) (hR : 0 < R)
    (hk : ∀ j, 0 < j → j < R → k ≠ squareBlock ell j) :
    spectrumBlockSum (p * dilate ((2 : ℤ)^ell) (lacunarySquare R)) k = spectrumBlockSum p k := by
  rw [spectrumBlockSum_squareProduct hw hscale hR]
  suffices h : (∑ j ∈ Finset.range R, if k = squareBlock ell j then
      spectrumMass p * (amplitude R j * ∑ i ∈ Finset.range j, amplitude R i) else 0) = 0 by
    rw [h, add_zero]
  apply Finset.sum_eq_zero
  intro j hj
  rcases j with _ | j
  · simp
  · exact ite_eq_right (hk _ (Nat.succ_pos _) (Finset.mem_range.mp hj))

theorem spectrumBlockSum_squareProduct_empty {p : Spectrum} {D : ℤ} {ell R k : ℕ}
    (hw : Within p D) (hscale : 8*(D+1) < (2 : ℤ)^ell) (hR : 0 < R)
    (hcut : D < (2 : ℤ)^k) (hk : ∀ j, 0 < j → j < R → k ≠ squareBlock ell j) :
    spectrumBlockSum (p * dilate ((2 : ℤ)^ell) (lacunarySquare R)) k = 0 :=
  (spectrumBlockSum_squareProduct_other hw hscale hR hk).trans
    (spectrumBlockSum_eq_zero_of_within hw hcut)

/-- Uniform one-step bound that can be iterated without locating the block in advance. -/
theorem spectrumBlockSum_squareProduct_le {p : Spectrum} {D : ℤ} {ell R : ℕ}
    (hp : Laurent.CoeffNonneg p) (hw : Within p D) (hscale : 8*(D+1) < (2 : ℤ)^ell)
    (hR : 0 < R) (k : ℕ) :
    spectrumBlockSum (p * dilate ((2 : ℤ)^ell) (lacunarySquare R)) k ≤
      max (spectrumBlockSum p k) (spectrumMass p * (2 / harmonicMass R)) := by
  by_cases ha : ∃ j, 0 < j ∧ j < R ∧ k = squareBlock ell j
  · obtain ⟨j,_,hj,rfl⟩ := ha
    exact (spectrumBlockSum_squareProduct_fresh_le hp hw hscale hj).trans (le_max_right _ _)
  · have hk (j : ℕ) (h₁ : 0 < j) (h₂ : j < R) : k ≠ squareBlock ell j :=
      fun h => ha ⟨j,h₁,h₂,h⟩
    rw [spectrumBlockSum_squareProduct_other hw hscale hR hk]
    exact le_max_left _ _

end Holland.Counterexample
