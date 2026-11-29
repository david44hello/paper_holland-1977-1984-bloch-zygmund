-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Holland.Estimates.Rearrangement
public import Holland.Estimates.PartialGrowth
public import Holland.Counterexample.Energy
public import Mathlib.Analysis.PSeries
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic

/-! # The extended rearrangement bound and the forcing half of Theorem 1.3(iv) -/

@[expose] public noncomputable section
namespace Holland.Estimates
open MeasureTheory Filter Holland.Paper
open scoped ENNReal Classical Topology

def smallEnergy (μ : Measure Torus) (k : ℕ) := if collarSum μ k ≤ 1 then blockEnergy μ k else 0

private theorem smallEnergy_nonneg (μ : Measure Torus) (k : ℕ) : 0 ≤ smallEnergy μ k := by
  unfold smallEnergy
  split_ifs <;> first | exact le_rfl | exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem rearranged_summable (bound : LocalWeak) (μ : Measure Torus) [IsProbabilityMeasure μ]
    (b : ℕ → ℝ) (hb : ∀ r, 0 ≤ b r) (hrank : DominatesRanks (blockSum μ) b)
    (hs : Summable (fun r : ℕ => b r/((r:ℝ)+1))) :
    Summable (smallEnergy μ) ∧ (∑' k, smallEnergy μ k) <
      361+448*(∑' r : ℕ, b r/((r:ℝ)+1)) := by
  let B := (114+224*Real.log 3) + 448*(∑' r : ℕ, b r/((r:ℝ)+1))
  have upper (I : Finset ℕ) : ∑ k ∈ I, smallEnergy μ k ≤ B := by
    let S := I.filter fun k => collarSum μ k ≤ 1
    obtain ⟨R,hR⟩ := finite_rearranged_energy bound μ b hb hrank S
      (fun k hk => (Finset.mem_filter.mp hk).2)
    have hr := hs.sum_le_tsum R (fun r _ => div_nonneg (hb r) (by positivity))
    change (∑ k ∈ I, if collarSum μ k ≤ 1 then blockEnergy μ k else 0) ≤ B
    rw [← Finset.sum_filter]
    exact hR.trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hr (by norm_num)))
  exact ⟨summable_of_sum_le (smallEnergy_nonneg μ) upper,
    (Real.tsum_le_of_sum_le (smallEnergy_nonneg μ) upper).trans_lt (by
      dsimp [B]; linarith [rearrangement_constant])⟩

/-- Equation (25) on the extended nonnegative reals. The companion theorem
above proves strictness whenever the right-hand series is finite. -/
theorem rearranged_extended (bound : LocalWeak) (μ : Measure Torus) [IsProbabilityMeasure μ]
    (b : ℕ → ℝ) (hb : ∀ r, 0 ≤ b r) (hrank : DominatesRanks (blockSum μ) b) :
    (∑' k, ENNReal.ofReal (smallEnergy μ k)) ≤
      361+448*(∑' r : ℕ, ENNReal.ofReal (b r/((r:ℝ)+1))) := by
  let f (r : ℕ) := b r/((r:ℝ)+1)
  have hf (r : ℕ) : 0 ≤ f r := div_nonneg (hb r) (by positivity)
  change _ ≤ 361+448*(∑' r, ENNReal.ofReal (f r))
  by_cases hs : Summable f
  · obtain ⟨he,hlt⟩ := rearranged_summable bound μ b hb hrank hs
    rw [← ENNReal.ofReal_tsum_of_nonneg (smallEnergy_nonneg μ) he, ← ENNReal.ofReal_tsum_of_nonneg hf hs]
    have h := ENNReal.ofReal_le_ofReal hlt.le
    change _ ≤ ENNReal.ofReal (361+448*∑' r, f r) at h
    have htotal : 0 ≤ ∑' r, f r := tsum_nonneg hf
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num)] at h
    simpa [f] using h
  · have hi : (∑' r, ENNReal.ofReal (f r)) = ⊤ := by
      by_contra h
      apply hs
      simpa only [ENNReal.toReal_ofReal, hf] using (ENNReal.hasSum_toReal h).summable
    simp [hi]

/-- Only finitely many discarded collars are needed to recover all square coefficients. -/
theorem square_summable_of_collar_tail (μ : Measure Torus) [IsProbabilityMeasure μ]
    (h : Summable (smallEnergy μ)) (ht : ∀ᶠ k in atTop, collarSum μ k ≤ 1) :
    Summable (fun n : ℤ => ‖fsCoeff μ n‖^2) := by
  have eq : smallEnergy μ =ᶠ[atTop] blockEnergy μ := ht.mono fun k hk => if_pos hk
  have hall : Summable (blockEnergy μ) := h.congr_cofinite (by simpa [Nat.cofinite_eq_atTop] using eq)
  apply (Holland.Counterexample.Energy.hasSum_int_sq μ _).summable
  apply summable_of_sum_range_le (c := ∑' k, blockEnergy μ k) (fun i => sq_nonneg _)
  intro N
  exact (partialEnergy_le_blocks μ N).trans (hall.sum_le_tsum _ fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem envelope_forces_square (bound : LocalWeak) (b : ℕ → ℝ) (hd : Antitone b)
    (hb : ∀ r, 0 ≤ b r) (hs : Summable (fun r : ℕ => b r/((r:ℝ)+1)))
    (μ : Measure Torus) [IsProbabilityMeasure μ] (hμ : ∀ k, blockSum μ k ≤ b k) :
    Summable (fun n : ℤ => ‖fsCoeff μ n‖^2) := by
  have he := (rearranged_summable bound μ b hb (dominatesRanks_of_antitone hd hμ) hs).1
  apply square_summable_of_collar_tail μ he
  have hK : ∃ K, b K < 1 := by
    by_contra! h
    have hn : Summable (fun n : ℕ => 1/((n:ℝ)+1)) :=
      hs.of_nonneg_of_le (fun n => by positivity) (fun n => div_le_div_of_nonneg_right (h n) (by positivity))
    apply Real.not_summable_one_div_natCast
    exact (summable_nat_add_iff 1).mp (by simpa using hn)
  obtain ⟨K,hK⟩ := hK
  filter_upwards [eventually_ge_atTop (K+1)] with k hk
  have small (i : ℕ) (hi : K ≤ i) : blockSum μ i ≤ 1 := (hμ i).trans ((hd hi).trans hK.le)
  unfold collarSum
  rw [if_neg (by omega : k ≠ 0)]
  exact max_le (small _ (by omega)) (max_le (small _ (by omega)) (small _ (by omega)))

end Holland.Estimates
