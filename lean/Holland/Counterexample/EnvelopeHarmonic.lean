-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SumOverResidueClass
public import Mathlib.Analysis.PSeries
import Mathlib.Tactic

/-! # Divergence after sampling an arbitrary decreasing block envelope -/

@[expose] public noncomputable section

namespace Holland.Counterexample.Envelope

open Filter

def shifted (b : ℕ → ℝ) (ell j : ℕ) := b (ell+4*(j+1))
def prefixMass (u : ℕ → ℝ) (j : ℕ) := ∑ i ∈ Finset.range (j+1), u i
def weightSum (u : ℕ → ℝ) (R : ℕ) := ∑ j ∈ Finset.range R, (u j)^2 / prefixMass u j

theorem positive_of_divergence {b : ℕ → ℝ} (hm : Antitone b) (hb : ∀ n, 0 ≤ b n)
    (hd : ¬ Summable (fun j => b j / ((j:ℝ)+1))) (n : ℕ) : 0 < b n := by
  by_contra! hn
  apply hd
  apply (summable_nat_add_iff n).mp
  have hz (j : ℕ) : b (j+n) = 0 := le_antisymm ((hm (show n ≤ j+n by omega)).trans hn) (hb _)
  simpa only [hz, zero_div] using (summable_zero : Summable (0:ℕ → ℝ))

theorem not_summable_shifted {b : ℕ → ℝ} (hm : Antitone b) (hb : ∀ n, 0 ≤ b n)
    (hd : ¬ Summable (fun j => b j / ((j:ℝ)+1))) (ell : ℕ) :
    ¬ Summable (fun j => shifted b ell j / ((j:ℝ)+1)) := by
  let f := fun j : ℕ => b j / ((j:ℝ)+1)
  have hf : Antitone f := by
    intro i j hij
    dsimp [f]
    exact div_le_div₀ (hb _) (hm hij) (by positivity) (by exact_mod_cast Nat.succ_le_succ hij)
  intro H
  apply hd
  apply (summable_indicator_mod_iff hf ((ell+4:ℕ) : ZMod 4)).mp
  apply (summable_indicator_mod_iff_summable 4 (ell+4) f).mpr
  refine Summable.of_nonneg_of_le (f := fun j => shifted b ell j / ((j:ℝ)+1))
    (fun j => div_nonneg (hb _) (by positivity)) (fun j => ?_) H
  dsimp only [f, shifted]
  rw [show 4*j+(ell+4) = ell+4*(j+1) by omega]
  exact div_le_div_of_nonneg_left (hb _) (by positivity) (by exact_mod_cast (show j+1 ≤ ell+4*(j+1)+1 by omega))

private theorem prefix_bound {u : ℕ → ℝ} (hu : ∀ j, 0 < u j) (N : ℕ) :
    (∑ j ∈ Finset.range N, prefixMass u j / ((j:ℝ)+1)^2) +
      2 * (∑ j ∈ Finset.range N, u j) / ((N:ℝ)+1) ≤
      2 * ∑ j ∈ Finset.range N, u j / ((j:ℝ)+1) := by
  induction N with
  | zero => simp
  | succ n ih =>
    let P := ∑ j ∈ Finset.range n, u j
    have hP : 0 ≤ P := Finset.sum_nonneg fun i _ => (hu i).le
    have hrec : prefixMass u n = P + u n := Finset.sum_range_succ _ _
    have hcoef : 1/((n:ℝ)+1)^2 + 2/((n:ℝ)+2) ≤ 2/((n:ℝ)+1) := by
      field_simp
      nlinarith [Nat.cast_nonneg n (α := ℝ)]
    have h := mul_le_mul_of_nonneg_left hcoef (add_nonneg hP (hu n).le)
    simp only [Finset.sum_range_succ, Nat.cast_succ, hrec]
    change _ + _ + 2*(P+u n)/((n:ℝ)+1+1) ≤ _
    change _ + 2*P/((n:ℝ)+1) ≤ _ at ih
    rw [show (n:ℝ)+1+1 = n+2 by ring]
    simp only [div_eq_mul_inv] at ih h ⊢
    linarith

theorem harmonic_le_weight {u : ℕ → ℝ} (hu : ∀ j, 0 < u j) (N : ℕ) :
    ∑ j ∈ Finset.range N, u j / ((j:ℝ)+1) ≤ 2 * weightSum u N := by
  let A := ∑ j ∈ Finset.range N, u j / ((j:ℝ)+1)
  let V := ∑ j ∈ Finset.range N, prefixMass u j / ((j:ℝ)+1)^2
  have hU (i : ℕ) : 0 < prefixMass u i := by
    rw [prefixMass, Finset.sum_range_succ]
    exact add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun j _ => (hu j).le) (hu i)
  have hM : 0 ≤ weightSum u N := Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (hU i).le
  have h₁ : A^2 ≤ weightSum u N * V := by
    apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
    · exact fun i _ => div_nonneg (sq_nonneg _) (hU i).le
    · exact fun i _ => div_nonneg (hU i).le (sq_nonneg _)
    · intro i _
      apply le_of_eq
      field_simp [(hU i).ne']
  have h₂ : V ≤ 2*A := by
    have hp := prefix_bound hu N
    have ht : 0 ≤ 2 * (∑ i ∈ Finset.range N, u i) / ((N:ℝ)+1) := by
      apply div_nonneg _ (by positivity)
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => (hu i).le)
    exact (le_add_of_nonneg_right ht).trans hp
  change A ≤ 2*weightSum u N
  by_contra! H
  have hA : 0 < A := by linarith
  nlinarith [mul_le_mul_of_nonneg_left h₂ hM, mul_pos (sub_pos.mpr H) hA]

theorem exists_weight_stage {b : ℕ → ℝ} (hm : Antitone b) (hb : ∀ n, 0 ≤ b n)
    (hd : ¬ Summable (fun j => b j / ((j:ℝ)+1))) (ell : ℕ) (T : ℝ) :
    ∃ N : ℕ, 2 ≤ N ∧ T ≤ weightSum (shifted b ell) N := by
  have hu (j : ℕ) : 0 < shifted b ell j := positive_of_divergence hm hb hd _
  have ht := (not_summable_iff_tendsto_nat_atTop_of_nonneg
    (fun j => div_nonneg (hu j).le (show 0 ≤ (j:ℝ)+1 by positivity))).mp
    (not_summable_shifted hm hb hd ell)
  obtain ⟨n,hn,H⟩ := ((eventually_ge_atTop 2).and (ht.eventually_ge_atTop (2*T))).exists
  exact ⟨n,hn,by linarith [harmonic_le_weight hu n]⟩

end Holland.Counterexample.Envelope
