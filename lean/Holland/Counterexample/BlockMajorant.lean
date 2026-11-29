-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Holland.Defs.Basic
public import Holland.Counterexample.DyadicKernel
import Mathlib.Tactic

/-! # Summation of nonnegative terms with dyadic block majorants -/

@[expose] public noncomputable section

namespace Holland.Counterexample

theorem sum_from_block_bounds {f b : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) (hz : f 0 = 0)
    (hb : Summable b) (h : ∀ k, ∑ n ∈ dyadicBlock k, f n ≤ b k) :
    Summable f ∧ ∑' n, f n ≤ ∑' k, b k := by
  classical
  have pos (k : ℕ) : 0 ≤ b k := (Finset.sum_nonneg fun i _ => hf i).trans (h k)
  have hpartial (s : Finset ℕ) : ∑ n ∈ s, f n ≤ ∑' k, b k := by
    let keys := (s.erase 0).image (Nat.log 2)
    have inc : s.erase 0 ⊆ keys.biUnion dyadicBlock := by
      intro n hn
      obtain ⟨hn0,_⟩ := Finset.mem_erase.mp hn
      exact Finset.mem_biUnion.mpr ⟨Nat.log 2 n, Finset.mem_image_of_mem _ hn,
        Finset.mem_Ico.mpr ⟨Nat.pow_log_le_self _ hn0, Nat.lt_pow_succ_log_self (by decide) _⟩⟩
    have disj (i j : ℕ) (hne : i ≠ j) : Disjoint (dyadicBlock i) (dyadicBlock j) := by
      apply Finset.disjoint_left.mpr
      intro n hi hj
      obtain ⟨hi₁,hi₂⟩ := Finset.mem_Ico.mp hi
      obtain ⟨hj₁,hj₂⟩ := Finset.mem_Ico.mp hj
      exact hne ((Nat.log_eq_of_pow_le_of_lt_pow hi₁ hi₂).symm.trans
        (Nat.log_eq_of_pow_le_of_lt_pow hj₁ hj₂))
    calc
      _ = ∑ i ∈ s.erase 0, f i := by
        symm
        apply Finset.sum_subset (Finset.erase_subset ..)
        intro i hi hn
        by_cases he : i = 0
        · simpa [he] using hz
        · exact (hn (Finset.mem_erase.mpr ⟨he,hi⟩)).elim
      _ ≤ ∑ i ∈ keys.biUnion dyadicBlock, f i :=
        Finset.sum_le_sum_of_subset_of_nonneg inc (fun i _ _ => hf i)
      _ = ∑ k ∈ keys, ∑ i ∈ dyadicBlock k, f i :=
        Finset.sum_biUnion (fun i _ j _ hij => disj i j hij)
      _ ≤ ∑ k ∈ keys, b k := Finset.sum_le_sum fun k _ => h k
      _ ≤ _ := hb.sum_le_tsum keys (fun i _ => pos i)
  exact ⟨summable_of_sum_le hf hpartial, Real.tsum_le_of_sum_le hf hpartial⟩

theorem compare_block {f c : ℕ → ℝ} {A : ℝ} {k : ℕ}
    (h : ∀ n ∈ dyadicBlock k, f n ≤ A*c n) :
    ∑ n ∈ dyadicBlock k, f n ≤ A * ∑ n ∈ dyadicBlock k, c n := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum h

end Holland.Counterexample
