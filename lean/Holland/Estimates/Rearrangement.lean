-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Holland.Estimates.HarmonicLayers
import Mathlib.Tactic

/-! # Rearranged dyadic energies and their finite truncations -/

@[expose] public noncomputable section
namespace Holland.Estimates
open MeasureTheory Set Filter Holland.Paper
open scoped Classical

/-- A decreasing rearrangement, or a larger decreasing majorant, counts every
finite collection above a positive threshold in its first ranks. Ranks start at zero. -/
def DominatesRanks (s b : ℕ → ℝ) : Prop :=
  ∀ (U : Finset ℕ) (t : ℝ), 0 < t → (∀ k ∈ U, t < s k) → ∀ r < U.card, t < b r

theorem dominatesRanks_of_antitone {s b : ℕ → ℝ} (hb : Antitone b) (h : ∀ k, s k ≤ b k) :
    DominatesRanks s b := by
  intro U t _ hU r hr
  by_contra! hbad
  have hsub : U ⊆ Finset.range r := by
    intro k hk
    apply Finset.mem_range.mpr
    by_contra! hkr
    exact (hU k hk).not_ge ((h k).trans ((hb hkr).trans hbad))
  simpa using hr.not_ge ((Finset.card_le_card hsub).trans_eq (Finset.card_range r))

private def adjacent (k : ℕ) : Finset ℕ := {k-1,k,k+1}

private theorem adjacent_symm {k r : ℕ} (h : r ∈ adjacent k) : k ∈ adjacent r := by
  simp [adjacent] at h ⊢
  omega

private theorem adjacent_card (k : ℕ) : (adjacent k).card ≤ 3 := by
  unfold adjacent
  calc
    _ ≤ ({k,k+1} : Finset ℕ).card + 1 := Finset.card_insert_le ..
    _ ≤ (({k+1} : Finset ℕ).card+1)+1 := Nat.add_le_add_right (Finset.card_insert_le ..) 1
    _ = _ := by simp

private theorem exceeds_neighbor (μ : Measure Torus) {k : ℕ} {t : ℝ} (ht : 0 < t)
    (hk : t < collarSum μ k) : ∃ r ∈ adjacent k, t < blockSum μ r := by
  unfold collarSum at hk
  rcases lt_max_iff.mp hk with h | h
  · split_ifs at h with he
    · linarith
    · exact ⟨k-1,by simp [adjacent],h⟩
  · rcases lt_max_iff.mp h with h | h
    · exact ⟨k,by simp [adjacent],h⟩
    · exact ⟨k+1,by simp [adjacent],h⟩

private theorem layer_exists {x : ℝ} (hx : 0 < x) (h1 : x ≤ 1) :
    ∃ j, layerWeight (j+1) < x ∧ x ≤ layerWeight j := by
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hx (by norm_num : (1/2:ℝ)<1)
  have hex : ∃ j, layerWeight (j+1) < x := ⟨n,
    lt_of_le_of_lt (by unfold layerWeight; rw [pow_succ]; nlinarith [layerWeight_pos n,
      (show 0 ≤ (1/2:ℝ)^n by positivity)]) hn⟩
  let j := Nat.find hex
  refine ⟨j,Nat.find_spec hex,?_⟩
  cases h : j with
  | zero => simpa [layerWeight] using h1
  | succ k =>
    exact le_of_not_gt (Nat.find_min hex (m := k) (by change k < j; omega))

private theorem small_blocks (localBound : LocalWeak) (μ : Measure Torus) [IsProbabilityMeasure μ]
    (b : ℕ → ℝ) (hb : ∀ r, 0 ≤ b r) (hrank : DominatesRanks (blockSum μ) b)
    (I : Finset ℕ) (hc : ∀ k ∈ I, collarSum μ k ∈ Ioc 0 1) :
    ∃ R : Finset ℕ, (∑ k ∈ I, ∑ n ∈ dyadicBlock k, ‖fsCoeff μ n‖^2) ≤
      (114+224*Real.log 3) + 448*(∑ r ∈ R, b r/((r:ℝ)+1)) := by
  let bin (k : ℕ) := if hk : k ∈ I then (layer_exists (hc k hk).1 (hc k hk).2).choose else 0
  have hbin (k : ℕ) (hk : k ∈ I) :
      layerWeight (bin k+1) < collarSum μ k ∧ collarSum μ k ≤ layerWeight (bin k) := by
    simpa [bin,hk] using (layer_exists (hc k hk).1 (hc k hk).2).choose_spec
  let J := I.image bin
  let L (j : ℕ) := I.filter fun k => bin k = j
  let U (j : ℕ) := (I.biUnion adjacent).filter fun r => layerWeight (j+1) < blockSum μ r
  have bound (j : ℕ) : (L j).card ≤ 3*(U j).card := by
    have sub : L j ⊆ (U j).biUnion adjacent := by
      intro k hk
      obtain ⟨hki,hj⟩ := Finset.mem_filter.mp hk
      obtain ⟨r,hr,ht⟩ := exceeds_neighbor μ (layerWeight_pos (j+1))
        (by simpa [← hj] using (hbin k hki).1)
      exact Finset.mem_biUnion.mpr ⟨r,Finset.mem_filter.mpr
        ⟨Finset.mem_biUnion.mpr ⟨k,hki,hr⟩,ht⟩,adjacent_symm hr⟩
    calc
      _ ≤ _ := Finset.card_le_card sub
      _ ≤ ∑ r ∈ U j, (adjacent r).card := Finset.card_biUnion_le
      _ ≤ ∑ _r ∈ U j, 3 := Finset.sum_le_sum fun r _ => adjacent_card r
      _ = _ := by simp [Nat.mul_comm]
  have rank (j r : ℕ) (hr : r < (U j).card) : layerWeight j < 2*b r := by
    have h := hrank (U j) _ (layerWeight_pos (j+1)) (fun k hk => (Finset.mem_filter.mp hk).2) r hr
    dsimp [layerWeight] at h ⊢
    rw [pow_succ] at h
    linarith
  obtain hharm := harmonic_layers J (fun j => (L j).card) (fun j => (U j).card) b hb
    (fun j _ => bound j) (fun j _ => rank j)
  let R := J.biUnion (fun j => Finset.range (U j).card)
  refine ⟨R, ?_⟩
  let E (k : ℕ) := ∑ n ∈ dyadicBlock k, ‖fsCoeff μ n‖^2
  have each (j : ℕ) : (∑ k ∈ L j, E k) ≤ 57*layerWeight j +
      112*layerWeight j*max 0 (Real.log (layerWeight j*(L j).card)) := by
    apply finite_block_energy localBound μ (L j) _ (layerWeight_pos j)
    intro k hk
    obtain ⟨hki,hj⟩ := Finset.mem_filter.mp hk
    simpa [← hj] using (hbin k hki).2
  have tot := Finset.sum_le_sum (s := J) (fun j _ => each j)
  have ident : (∑ j ∈ J, ∑ k ∈ L j, E k) = ∑ k ∈ I, E k :=
    Finset.sum_fiberwise_of_maps_to (fun k hk => Finset.mem_image_of_mem bin hk) E
  rw [ident,Finset.sum_add_distrib, ← Finset.mul_sum] at tot
  simp_rw [mul_assoc (112:ℝ),← Finset.mul_sum] at tot
  change _ ≤ 2*Real.log 3 + 4 * ∑ r ∈ R, b r/((r:ℝ)+1) at hharm
  change (∑ k ∈ I, E k) ≤ _
  linarith [weight_sum_le_two J]

theorem finite_rearranged_energy (localBound : LocalWeak) (μ : Measure Torus) [IsProbabilityMeasure μ]
    (b : ℕ → ℝ) (hb : ∀ r, 0 ≤ b r) (hrank : DominatesRanks (blockSum μ) b)
    (I : Finset ℕ) (hc : ∀ k ∈ I, collarSum μ k ≤ 1) :
    ∃ R : Finset ℕ, (∑ k ∈ I, ∑ n ∈ dyadicBlock k, ‖fsCoeff μ n‖^2) ≤
      (114+224*Real.log 3) + 448*(∑ r ∈ R, b r/((r:ℝ)+1)) := by
  let A := I.filter fun k => 0 < collarSum μ k
  obtain ⟨R,hR⟩ := small_blocks localBound μ b hb hrank A (fun k hk =>
    ⟨(Finset.mem_filter.mp hk).2,hc k (Finset.mem_filter.mp hk).1⟩)
  refine ⟨R, ?_⟩
  convert hR using 1
  symm
  apply Finset.sum_subset (Finset.filter_subset ..)
  intro k hk hn
  have hcz : collarSum μ k ≤ 0 := le_of_not_gt fun hp => hn (Finset.mem_filter.mpr ⟨hk,hp⟩)
  have hs : blockSum μ k ≤ 0 := (le_max_left ..).trans ((le_max_right ..).trans hcz)
  apply Finset.sum_eq_zero
  intro n hnk
  have hle := Finset.single_le_sum (f := fun n : ℕ => ‖fsCoeff μ n‖) (fun i _ => norm_nonneg _) hnk
  have hz : ‖fsCoeff μ n‖ = 0 := le_antisymm (hle.trans hs) (norm_nonneg _)
  simp [hz]

end Holland.Estimates
