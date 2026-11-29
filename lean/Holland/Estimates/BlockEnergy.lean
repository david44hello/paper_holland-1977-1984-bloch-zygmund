-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Holland.Estimates.LayerCake
import Mathlib.Tactic

/-! # Energy on a finite set of dyadic blocks (Lemma 5.3) -/

@[expose] public noncomputable section
namespace Holland.Estimates
open MeasureTheory Set Holland.Paper
open scoped Classical

/-- On the upper part of the distribution integrate only above the cutoff.
The baseline term τ*x pays for the endpoint τ² of each heavy coefficient. -/
theorem truncated_energy (x : ℕ → ℝ) (s : Finset ℕ) {τ w C : ℝ}
    (hτ : 0 < τ) (hτw : τ ≤ w) (hx : ∀ i ∈ s, x i ∈ Icc 0 w)
    (hc : ∀ u ⊆ s, ∀ t : ℝ, 0 < t → countAbove x u t ≤ C/t^2) :
    ∑ i ∈ s, (x i)^2 ≤ τ * (∑ i ∈ s, x i) + 2*C*Real.log (w/τ) := by
  let H := s.filter (fun i => τ ≤ x i)
  let f (t : ℝ) := 2*t
  have hf : IntervalIntegrable f volume τ w :=
    (continuous_const.mul continuous_id).intervalIntegrable ..
  have hg : IntervalIntegrable (fun t : ℝ => (2*C)*t⁻¹) volume τ w := by
    apply IntervalIntegrable.const_mul
    apply ContinuousOn.intervalIntegrable
    apply continuousOn_id.inv₀
    intro t ht
    rw [uIcc_of_le hτw] at ht
    exact (hτ.trans_le ht.1).ne'
  have integ : (∑ i ∈ H, ∫ t in τ..x i, f t) ≤ 2*C*Real.log (w/τ) := by
    rw [interval_layer_on x H τ w f (fun i hi =>
      ⟨(Finset.mem_filter.mp hi).2,(hx i (Finset.mem_filter.mp hi).1).2⟩) hf]
    calc
      _ ≤ ∫ t in τ..w, (2*C)*t⁻¹ := by
        apply intervalIntegral.integral_mono_on_of_le_Ioo hτw (layer_integrable x H w f hf) hg
        intro t ht
        have ht0 := hτ.trans ht.1
        have h := mul_le_mul_of_nonneg_right (hc H (Finset.filter_subset ..) t ht0)
          (show 0 ≤ f t by dsimp [f]; positivity)
        exact h.trans_eq (by dsimp [f]; field_simp <;> ring)
      _ = _ := by rw [intervalIntegral.integral_const_mul,integral_inv_of_pos hτ (hτ.trans_le hτw)]
  calc
    _ ≤ ∑ i ∈ s, (τ*x i + if τ ≤ x i then ∫ t in τ..x i, f t else 0) := by
      apply Finset.sum_le_sum
      intro i hi
      split_ifs with h
      · have hfint : (∫ t in τ..x i, f t) = 2 * (∫ t in τ..x i, t) :=
          intervalIntegral.integral_const_mul (2:ℝ) (fun t : ℝ => t)
        rw [hfint, integral_id]
        nlinarith [mul_nonneg hτ.le (sub_nonneg.mpr h)]
      · have hh := mul_le_mul_of_nonneg_right (le_of_not_ge h) (hx i hi).1
        nlinarith
    _ = τ * (∑ i ∈ s, x i) + ∑ i ∈ H, ∫ t in τ..x i, f t := by
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_filter]
    _ ≤ _ := add_le_add (le_refl _) integ

theorem sum_block_union (I : Finset ℕ) (x : ℕ → ℝ) :
    ∑ n ∈ I.biUnion dyadicBlock, x n = ∑ k ∈ I, ∑ n ∈ dyadicBlock k, x n := by
  apply Finset.sum_biUnion
  intro i _ j _ hij
  apply Finset.disjoint_left.mpr
  intro n hi hj
  obtain ⟨hli,hui⟩ := Finset.mem_Ico.mp hi
  obtain ⟨hlj,huj⟩ := Finset.mem_Ico.mp hj
  exact hij ((Nat.log_eq_of_pow_le_of_lt_pow hli hui).symm.trans
    (Nat.log_eq_of_pow_le_of_lt_pow hlj huj))

/-- Lemma 5.3. The stronger baseline w also gives the published 57w. -/
theorem finite_block_energy (localBound : LocalWeak) (μ : Measure Torus) [IsProbabilityMeasure μ]
    (I : Finset ℕ) (w : ℝ) (hw : 0 < w) (hcol : ∀ k ∈ I, collarSum μ k ≤ w) :
    (∑ k ∈ I, ∑ n ∈ dyadicBlock k, ‖fsCoeff μ n‖^2) ≤
      57*w + 112*w*max 0 (Real.log (w*I.card)) := by
  let S := I.biUnion dyadicBlock
  let x (n : ℕ) := ‖fsCoeff μ n‖
  have hblock (k : ℕ) (hk : k ∈ I) : blockSum μ k ≤ w :=
    (le_max_left (blockSum μ k) _).trans ((le_max_right ..).trans (hcol k hk))
  have hx (n : ℕ) (hn : n ∈ S) : x n ∈ Icc 0 w := by
    obtain ⟨k,hk,hkn⟩ := Finset.mem_biUnion.mp hn
    exact ⟨norm_nonneg _, (Finset.single_le_sum (f := x) (fun i _ => norm_nonneg _) hkn).trans
      (hblock k hk)⟩
  have mass : ∑ n ∈ S, x n ≤ w*I.card := by
    rw [sum_block_union]
    calc
      _ ≤ ∑ _k ∈ I, w := Finset.sum_le_sum fun k hk => hblock k hk
      _ = _ := by simp [mul_comm]
  have hlog : 0 ≤ 112*w*max 0 (Real.log (w*I.card)) := by positivity
  rw [← sum_block_union]
  change (∑ n ∈ S, (x n)^2) ≤ _
  by_cases hsmall : w*I.card ≤ 1
  · calc
      _ ≤ ∑ n ∈ S, w*x n := Finset.sum_le_sum fun n hn => by
        simpa [pow_two] using mul_le_mul_of_nonneg_right (hx n hn).2 (hx n hn).1
      _ = w*(∑ n ∈ S, x n) := (Finset.mul_sum ..).symm
      _ ≤ w*1 := mul_le_mul_of_nonneg_left (mass.trans hsmall) hw.le
      _ ≤ _ := by linarith
  · have hcpos : 0 < (I.card : ℝ) := by
      by_contra! hz
      have := mul_nonpos_of_nonneg_of_nonpos hw.le hz
      linarith
    let τ := (I.card : ℝ)⁻¹
    have hτ : 0 < τ := inv_pos.mpr hcpos
    have hτw : τ ≤ w := by
      dsimp [τ]
      rw [inv_eq_one_div,div_le_iff₀ hcpos]
      exact le_of_lt (lt_of_not_ge hsmall)
    have hc (u : Finset ℕ) (hu : u ⊆ S) (t : ℝ) (ht : 0 < t) :
        countAbove x u t ≤ 56*w/t^2 := by
      obtain ⟨hf,hbound,_⟩ := localBound μ inferInstance (I : Set ℕ) w t hw ht hcol
      let A := u.filter fun n => t ≤ x n
      have hsub : A ⊆ hf.toFinset := by
        intro n hn
        obtain ⟨hnu,htn⟩ := Finset.mem_filter.mp hn
        obtain ⟨k,hk,hkn⟩ := Finset.mem_biUnion.mp (hu hnu)
        exact hf.mem_toFinset.mpr ⟨⟨k,hk,hkn⟩,htn⟩
      rw [Set.ncard_eq_toFinset_card _ hf] at hbound
      exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans hbound
    have base := mul_le_mul_of_nonneg_left mass hτ.le
    have he : τ*(w*I.card) = w := by dsimp [τ]; field_simp
    have hr : w/τ = w*I.card := by simp [τ,div_eq_mul_inv]
    have bound := truncated_energy x S hτ hτw hx hc
    rw [hr] at bound
    have last := mul_le_mul_of_nonneg_left (le_max_right 0 (Real.log (w*I.card)))
      (show 0 ≤ 112*w by positivity)
    linarith

end Holland.Estimates
