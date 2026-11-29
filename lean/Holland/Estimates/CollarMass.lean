-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Holland.Estimates.Collars
import Mathlib.Tactic

/-! # The six-block mass bound for a signed frequency collar -/

@[expose] public noncomputable section
namespace Holland.Estimates
open MeasureTheory

def lowerBlock : ℕ → Finset ℕ
  | 0 => ∅
  | k+1 => dyadicBlock k

def window (k : ℕ) := lowerBlock k ∪ dyadicBlock k ∪ dyadicBlock (k+1)

def signedWindow (k : ℕ) :=
  (window k).image (fun n : ℕ => (n : ℤ)) ∪ (window k).image (fun n : ℕ => -(n : ℤ))

theorem sum_union_bound {ι : Type*} [DecidableEq ι] (A B : Finset ι)
    (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∑ i ∈ A ∪ B, f i ≤ (∑ i ∈ A, f i) + ∑ i ∈ B, f i := by
  have h := Finset.sum_nonneg (s := A ∩ B) fun i _ => hf i
  have e := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := f)
  linarith

theorem natAbs_mem_window {k : ℕ} {m : ℤ} (h : collar k m) : m.natAbs ∈ window k := by
  obtain ⟨hl,hu⟩ := h
  have hl' : 2^k ≤ 2*m.natAbs := by exact_mod_cast (show (2:ℤ)^k ≤ 2*(m.natAbs:ℤ) by simpa using hl)
  have hu' : m.natAbs < 4*2^k := by exact_mod_cast (show (m.natAbs:ℤ) < 4*(2:ℤ)^k by simpa using hu)
  cases k with
  | zero => simp [window,lowerBlock,dyadicBlock] <;> omega
  | succ j =>
    simp only [window,lowerBlock,Finset.mem_union,dyadicBlock,Finset.mem_Ico,pow_succ] at *
    omega

theorem mem_signedWindow {k : ℕ} {m : ℤ} (h : collar k m) : m ∈ signedWindow k := by
  have hw := natAbs_mem_window h
  by_cases hm : 0 ≤ m
  · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_, hw, by simp [abs_of_nonneg hm]⟩)
  · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, hw, by simp [abs_of_neg (lt_of_not_ge hm)]⟩)

theorem sum_window (μ : Measure Torus) (k : ℕ) :
    ∑ n ∈ window k, ‖fsCoeff μ n‖ ≤ 3*collarSum μ k := by
  let f (n : ℕ) := ‖fsCoeff μ n‖
  have h1 := sum_union_bound (lowerBlock k ∪ dyadicBlock k) (dyadicBlock (k+1)) f (fun _ => norm_nonneg _)
  have h2 := sum_union_bound (lowerBlock k) (dyadicBlock k) f (fun _ => norm_nonneg _)
  have hl : (∑ n ∈ lowerBlock k, f n) = if k=0 then 0 else blockSum μ (k-1) := by
    cases k <;> simp [lowerBlock,f,blockSum]
  rw [hl] at h2
  let b := if k=0 then 0 else blockSum μ (k-1)
  have l₁ : b ≤ collarSum μ k := le_max_left .. 
  have l₂ : blockSum μ k ≤ collarSum μ k := (le_max_left ..).trans (le_max_right ..)
  have l₃ : blockSum μ (k+1) ≤ collarSum μ k := (le_max_right ..).trans (le_max_right ..)
  change (∑ n ∈ window k, f n) ≤ 3*collarSum μ k
  change (∑ n ∈ window k, f n) ≤ _ + blockSum μ (k+1) at h1
  change _ ≤ b + blockSum μ k at h2
  linarith

theorem collar_budget (μ : Measure Torus) (k : ℕ) (s : Finset ℤ) (hs : ∀ m ∈ s, collar k m) :
    ∑ m ∈ s, ‖fsCoeff μ (-m)‖ ≤ 6 * collarSum μ k := by
  let f (n : ℤ) := ‖fsCoeff μ (-n)‖
  have hsub : s ⊆ signedWindow k := fun m hm => mem_signedWindow (hs m hm)
  have A := Finset.sum_le_sum_of_subset_of_nonneg (f := f) hsub (fun i _ _ => norm_nonneg _)
  have B := sum_union_bound ((window k).image (fun n : ℕ => (n : ℤ)))
    ((window k).image (fun n : ℕ => -(n : ℤ))) f (fun _ => norm_nonneg _)
  rw [Finset.sum_image (fun _ _ _ _ h => Int.ofNat_inj.mp h),
    Finset.sum_image (fun _ _ _ _ h => Int.ofNat_inj.mp (neg_inj.mp h))] at B
  change (∑ m ∈ s, f m) ≤ _
  have C := sum_window μ k
  have hp (n : ℕ) : f n = ‖fsCoeff μ n‖ := by simp [f,fsCoeff_neg,Complex.norm_conj]
  have hn (n : ℕ) : f (- (n : ℤ)) = ‖fsCoeff μ n‖ := by simp [f]
  simp only [hp,hn] at B
  change (∑ m ∈ signedWindow k, f m) ≤ _ at B
  linarith

end Holland.Estimates
