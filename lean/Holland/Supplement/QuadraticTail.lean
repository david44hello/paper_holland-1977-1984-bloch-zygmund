-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.PSeries
import Mathlib.Tactic

/-! # The two tails of a quadratically decaying sequence on the integers
Telescoping on each half-line gives the explicit factor two. -/

@[expose] public noncomputable section
namespace Holland.Supplement.QuadraticTail

def far (h : ℤ → ℝ) (H : ℕ) (l : ℤ) := if (H : ℤ) < |l| then h l else 0

theorem far_summable {h : ℤ → ℝ} (hs : Summable h) (hp : ∀ l, 0 ≤ h l) (H : ℕ) :
    Summable (far h H) :=
  Summable.of_nonneg_of_le (fun l ↦ by unfold far; split <;> simp [hp])
    (fun l ↦ by unfold far; split <;> simp [hp]) hs

private theorem half {C : ℝ} (hC : 0 ≤ C) {H : ℕ} (hH : 0 < H) {u : ℕ → ℝ}
    (hs : Summable u) (hsmall : ∀ n, n < H → u n = 0)
    (hlarge : ∀ n, H ≤ n → u n ≤ C/((n:ℝ)+1)^2) :
    ∑' n, u n ≤ C/(H:ℝ) := by
  have partial_bound (N : ℕ) :
      ∑ n ∈ Finset.range N, u n ≤ C/(H:ℝ) - C/((max H N : ℕ):ℝ) := by
    induction N with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      by_cases h : H ≤ n
      · rw [max_eq_right h] at ih
        rw [max_eq_right (by omega : H ≤ n+1),Nat.cast_succ]
        have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
        have step : C/((n:ℝ)+1)^2 ≤ C/(n:ℝ)-C/((n:ℝ)+1) := by
          field_simp [hn.ne', (show (n:ℝ)+1 ≠ 0 by positivity)]
          nlinarith [mul_nonneg hC (show 0 ≤ (n:ℝ)+1 by positivity)]
        linarith [hlarge n h]
      · have hn : n < H := by omega
        rw [hsmall n hn,add_zero,max_eq_left (by omega : n+1 ≤ H)]
        simpa only [max_eq_left hn.le] using ih
  apply le_of_tendsto' hs.hasSum.tendsto_sum_nat
  intro N
  exact (partial_bound N).trans (sub_le_self _ (div_nonneg hC (Nat.cast_nonneg _)))

theorem bound {h : ℤ → ℝ} {C : ℝ} (hs : Summable h) (hp : ∀ l, 0 ≤ h l)
    (hC : 0 ≤ C) (hq : ∀ l : ℤ, h l ≤ C/(1+(l:ℝ)^2)) {H : ℕ} (hH : 0 < H) :
    ∑' l, far h H l ≤ 2*C/(H:ℝ) := by
  let F := far h H
  have hF : Summable F := far_summable hs hp H
  have bound_side (s : ℕ → ℤ) (hi : Function.Injective s) (ha : ∀ n, |s n| = (n:ℤ)+1) :
      ∑' n, F (s n) ≤ C/(H:ℝ) := by
    apply half hC hH (hF.comp_injective hi)
    · intro n hn
      simp [F,far,ha,show ¬ (H:ℤ) < (n:ℤ)+1 by omega]
    · intro n hn
      change F (s n) ≤ _
      rw [show F (s n) = h (s n) by simp [F,far,ha,show (H:ℤ)<(n:ℤ)+1 by omega]]
      have eq : ((s n:ℤ):ℝ)^2 = ((n:ℝ)+1)^2 := by
        have hab : |((s n:ℤ):ℝ)| = (n:ℝ)+1 := by exact_mod_cast ha n
        rw [← hab,sq_abs]
      refine (hq _).trans ?_
      rw [eq]
      exact div_le_div_of_nonneg_left hC (by positivity) (by linarith)
  have hi₁ : Function.Injective (fun n : ℕ ↦ (n:ℤ)+1) := by intro i j e; dsimp at e; omega
  have hi₂ : Function.Injective (fun n : ℕ ↦ -((n:ℤ)+1)) := by intro i j e; dsimp at e; omega
  have h₁ := bound_side _ hi₁ (fun n ↦ abs_of_nonneg (by positivity))
  have h₂ := bound_side _ hi₂ (fun n ↦ by rw [abs_neg,abs_of_nonneg (by positivity)])
  change ∑' l, F l ≤ _
  rw [tsum_of_add_one_of_neg_add_one (hF.comp_injective hi₁) (hF.comp_injective hi₂)]
  have h₀ : F 0 = 0 := by simp [F,far]
  rw [h₀,add_zero]
  calc
    _ ≤ C/(H:ℝ) + C/(H:ℝ) := add_le_add h₁ h₂
    _ = _ := by ring

end Holland.Supplement.QuadraticTail
