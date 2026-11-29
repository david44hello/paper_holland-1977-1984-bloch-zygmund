-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Holland.Estimates.BlockEnergy
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Tactic

/-! # Finite harmonic rearrangement estimates for Proposition 5.4(b) -/

@[expose] public noncomputable section
namespace Holland.Estimates
open Finset
open scoped Classical

def layerWeight (j : ℕ) : ℝ := (1/2 : ℝ)^j

theorem layerWeight_pos (j : ℕ) : 0 < layerWeight j := pow_pos (by norm_num) j

theorem layerWeight_le_one (j : ℕ) : layerWeight j ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

private theorem geom_window (S : Finset ℕ) {m : ℕ} (hm : ∀ j ∈ S, m ≤ j) :
    ∑ j ∈ S, layerWeight j ≤ 2*layerWeight m := by
  let n := S.sup id + 1
  have hsub : S ⊆ Ico m n := fun j hj => mem_Ico.mpr ⟨hm j hj,
    Nat.lt_succ_of_le (le_sup (f := id) hj)⟩
  calc
    _ ≤ ∑ j ∈ Ico m n, layerWeight j :=
      sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => (layerWeight_pos j).le)
    _ ≤ (1/2:ℝ)^m / (1-1/2) := geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)
    _ = _ := by unfold layerWeight; ring

theorem weight_sum_le_two (S : Finset ℕ) : ∑ j ∈ S, layerWeight j ≤ 2 := by
  simpa [layerWeight] using geom_window S (m := 0) (fun _ _ => Nat.zero_le _)

private theorem restricted_sum (S : Finset ℕ) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ j ∈ S, layerWeight j < 2*b) : ∑ j ∈ S, layerWeight j ≤ 4*b := by
  by_cases hs : S.Nonempty
  · have lim := geom_window S (m := S.min' hs) (fun j hj => S.min'_le j hj)
    linarith [h _ (S.min'_mem hs)]
  · simp [Finset.not_nonempty_iff_eq_empty.mp hs, hb]

private theorem log_card_le (j c m : ℕ) (hc : c ≤ 3*m) :
    max 0 (Real.log (layerWeight j*c)) ≤ Real.log 3 + ∑ r ∈ range m, 1/((r:ℝ)+1) := by
  have hlog : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hsum : 0 ≤ ∑ r ∈ range m, 1/((r:ℝ)+1) := sum_nonneg fun _ _ => by positivity
  apply max_le (by linarith)
  by_cases hn : c=0
  · simpa only [hn,Nat.cast_zero,mul_zero,Real.log_zero] using add_nonneg hlog hsum
  have hm : 0 < m := by omega
  have cm : (c:ℝ) ≤ 3*m := by exact_mod_cast hc
  have harg : 0 < layerWeight j*c := mul_pos (layerWeight_pos j) (by exact_mod_cast Nat.pos_of_ne_zero hn)
  have hbound : layerWeight j*c ≤ 3*m := by
    exact (mul_le_of_le_one_left (Nat.cast_nonneg c) (layerWeight_le_one j)).trans cm
  have lh := Real.log_le_log harg hbound
  rw [Real.log_mul (by norm_num) (by exact_mod_cast hm.ne' : (m:ℝ) ≠ 0)] at lh
  have mh := log_le_harmonic_floor (m:ℝ) (Nat.cast_nonneg m)
  simp only [Nat.floor_natCast, harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast,
    Nat.cast_add, Nat.cast_one, Rat.cast_add, Rat.cast_one,one_div] at *
  linarith

/-- Reverse the finite sum over dyadic height and harmonic rank. A rank r
is charged only when the dyadic height is strictly less than 2*b r. -/
theorem harmonic_layers (J : Finset ℕ) (c m : ℕ → ℕ) (b : ℕ → ℝ)
    (hb : ∀ r, 0 ≤ b r) (hc : ∀ j ∈ J, c j ≤ 3*m j)
    (hr : ∀ j ∈ J, ∀ r < m j, layerWeight j < 2*b r) :
    let R := J.biUnion (fun j => range (m j))
    ∑ j ∈ J, layerWeight j * max 0 (Real.log (layerWeight j*c j)) ≤
      2*Real.log 3 + 4 * ∑ r ∈ R, b r/((r:ℝ)+1) := by
  let R := J.biUnion (fun j => range (m j))
  change _ ≤ 2*Real.log 3 + 4 * ∑ r ∈ R, b r/((r:ℝ)+1)
  have row (j : ℕ) (hj : j ∈ J) :
      layerWeight j * (∑ r ∈ range (m j), 1/((r:ℝ)+1)) =
      ∑ r ∈ R, (if r < m j then layerWeight j else 0)/((r:ℝ)+1) := by
    rw [mul_sum]
    have hsub : range (m j) ⊆ R := fun r h => mem_biUnion.mpr ⟨j,hj,h⟩
    calc
      _ = ∑ r ∈ range (m j), (if r < m j then layerWeight j else 0)/((r:ℝ)+1) := by
        apply sum_congr rfl
        intro r h
        rw [if_pos (mem_range.mp h)]
        ring
      _ = _ := sum_subset hsub fun r _ hn => by simp [show ¬r<m j by simpa using hn]
  have col (r : ℕ) : (∑ j ∈ J, (if r < m j then layerWeight j else 0)/((r:ℝ)+1)) ≤
      4*(b r/((r:ℝ)+1)) := by
    rw [← sum_div, ← sum_filter]
    have h := restricted_sum (J.filter (fun j => r < m j)) (hb r) (fun j hj =>
      hr j (mem_filter.mp hj).1 r (mem_filter.mp hj).2)
    exact (div_le_div_of_nonneg_right h (by positivity)).trans_eq (by ring)
  calc
    _ ≤ ∑ j ∈ J, layerWeight j * (Real.log 3 + ∑ r ∈ range (m j), 1/((r:ℝ)+1)) :=
      sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (log_card_le j _ _ (hc j hj)) (layerWeight_pos j).le
    _ = (∑ j ∈ J, layerWeight j)*Real.log 3 +
        ∑ r ∈ R, ∑ j ∈ J, (if r < m j then layerWeight j else 0)/((r:ℝ)+1) := by
      simp_rw [mul_add,sum_add_distrib,sum_mul]
      congr 1
      rw [sum_comm]
      exact sum_congr rfl row
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right (weight_sum_le_two J) (Real.log_nonneg (by norm_num)))
      (by rw [mul_sum]; exact sum_le_sum fun r _ => col r)

theorem rearrangement_constant : 114 + 224*Real.log 3 < 361 := by
  linarith [Real.log_three_lt_d9]

end Holland.Estimates
