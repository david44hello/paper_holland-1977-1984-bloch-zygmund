-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Holland.Estimates.EnvelopeUpper
import Mathlib.Tactic

/-! # The decreasing rearrangement and the finite-p consequence of Proposition 5.4(b) -/

@[expose] public noncomputable section
namespace Holland.Estimates
open Set Finset Filter MeasureTheory Holland.Paper
open scoped Classical Topology

def rankCuts (s : ℕ → ℝ) (r : ℕ) : Set ℝ :=
  {x | ∃ U : Finset ℕ, r < U.card ∧ ∀ i ∈ U, x ≤ s i}

/-- Rank zero is the largest block size. The strict-level characterization
also covers sequences with zeros and infinitely many positive entries. -/
def decreasingRank (s : ℕ → ℝ) (r : ℕ) : ℝ := sSup (rankCuts s r)

private theorem zero_mem_cuts {s : ℕ → ℝ} (h : ∀ i, 0 ≤ s i) (r : ℕ) : 0 ∈ rankCuts s r :=
  ⟨range (r+1),by simp,fun i _ => h i⟩

private theorem cuts_bdd {s : ℕ → ℝ} (hb : BddAbove (Set.range s)) (r : ℕ) :
    BddAbove (rankCuts s r) := by
  obtain ⟨B,hB⟩ := hb
  refine ⟨B,?_⟩
  rintro x ⟨U,hU,hx⟩
  obtain ⟨i,hi⟩ := card_pos.mp (Nat.zero_lt_of_lt hU)
  exact (hx i hi).trans (hB (Set.mem_range_self i))

theorem rank_nonneg {s : ℕ → ℝ} (h : ∀ i, 0 ≤ s i) (hb : BddAbove (Set.range s)) (r : ℕ) :
    0 ≤ decreasingRank s r := le_csSup (cuts_bdd hb r) (zero_mem_cuts h r)

theorem rank_antitone {s : ℕ → ℝ} (h : ∀ i, 0 ≤ s i) (hb : BddAbove (Set.range s)) :
    Antitone (decreasingRank s) := by
  intro i j hij
  apply csSup_le ⟨0,zero_mem_cuts h j⟩
  rintro x ⟨U,hU,hx⟩
  exact le_csSup (cuts_bdd hb i) ⟨U,hij.trans_lt hU,hx⟩

theorem lt_rank_iff {s : ℕ → ℝ} (h : ∀ i, 0 ≤ s i) (hb : BddAbove (Set.range s)) (r : ℕ) (t : ℝ) :
    t < decreasingRank s r ↔ ∃ U : Finset ℕ, r < U.card ∧ ∀ i ∈ U, t < s i := by
  rw [decreasingRank,lt_csSup_iff (cuts_bdd hb r) ⟨0,zero_mem_cuts h r⟩]
  constructor
  · rintro ⟨x,⟨U,hU,hx⟩,ht⟩
    exact ⟨U,hU,fun i hi => ht.trans_le (hx i hi)⟩
  · rintro ⟨U,hU,ht⟩
    have hne := card_pos.mp (Nat.zero_lt_of_lt hU)
    exact ⟨U.inf' hne s,⟨U,hU,fun i hi => inf'_le _ hi⟩,by simpa using ht⟩

theorem ranks_control {s : ℕ → ℝ} (h : ∀ i, 0 ≤ s i) (hb : BddAbove (Set.range s)) :
    DominatesRanks s (decreasingRank s) :=
  fun U t _ ht r hr => (lt_rank_iff h hb r t).mpr ⟨U,hr,ht⟩

/-- Proposition 5.4(b) for the decreasing rearrangement of the actual block masses. -/
theorem rearrangement_bound (bound : LocalWeak) (μ : Measure Torus) [IsProbabilityMeasure μ]
    (hs : Tendsto (blockSum μ) atTop (𝓝 0)) :
    let b := decreasingRank (blockSum μ)
    (∑' k, ENNReal.ofReal (smallEnergy μ k)) ≤
      361+448*(∑' r : ℕ, ENNReal.ofReal (b r/((r:ℝ)+1))) :=
  rearranged_extended bound μ _ (rank_nonneg (blockSum_nonneg μ) hs.bddAbove_range)
    (ranks_control (blockSum_nonneg μ) hs.bddAbove_range)

theorem rearrangement_finite_rhs (bound : LocalWeak) (μ : Measure Torus) [IsProbabilityMeasure μ]
    (hs : Tendsto (blockSum μ) atTop (𝓝 0))
    (h : Summable (fun r : ℕ => decreasingRank (blockSum μ) r/((r:ℝ)+1))) :
    let b := decreasingRank (blockSum μ)
    (∑' k, smallEnergy μ k) < 361+448*(∑' r : ℕ, b r/((r:ℝ)+1)) ∧
      Summable (fun n : ℤ => ‖fsCoeff μ n‖^2) := by
  obtain ⟨he,ht⟩ := rearranged_summable bound μ _ (rank_nonneg (blockSum_nonneg μ) hs.bddAbove_range)
    (ranks_control (blockSum_nonneg μ) hs.bddAbove_range) h
  refine ⟨ht,square_summable_of_collar_tail μ he ?_⟩
  obtain ⟨K,hK⟩ := eventually_atTop.mp (hs.eventually_lt_const (by norm_num : (0:ℝ)<1))
  filter_upwards [eventually_ge_atTop (K+1)] with k hk
  unfold collarSum
  rw [if_neg (by omega : k ≠ 0)]
  exact max_le (hK _ (by omega)).le (max_le (hK _ (by omega)).le (hK _ (by omega)).le)

theorem rank_power_harmonic {s : ℕ → ℝ} (h : ∀ i, 0 ≤ s i) (hb : BddAbove (Set.range s))
    {p : ℝ} (hp : 0 < p) (hs : Summable (fun i => s i ^ p)) :
    Summable (fun r : ℕ => decreasingRank s r / ((r:ℝ)+1)) := by
  let D := ∑' i, s i ^ p
  have hD : 0 ≤ D := tsum_nonneg fun i => Real.rpow_nonneg (h i) _
  have bound (r : ℕ) : decreasingRank s r ≤ (D/((r:ℝ)+1))^p⁻¹ := by
    apply csSup_le ⟨0,zero_mem_cuts h r⟩
    rintro x ⟨U,hU,hx⟩
    by_cases h0 : 0 ≤ x
    · apply (Real.le_rpow_inv_iff_of_pos h0 (by positivity) hp).mpr
      apply (le_div_iff₀ (by positivity : 0 < (r:ℝ)+1)).mpr
      calc
        x^p*((r:ℝ)+1) ≤ x^p*U.card := mul_le_mul_of_nonneg_left
          (by exact_mod_cast hU : (r:ℝ)+1 ≤ U.card) (Real.rpow_nonneg h0 _)
        _ = ∑ _i ∈ U, x^p := by simp [mul_comm]
        _ ≤ ∑ i ∈ U, s i^p := sum_le_sum fun i hi => Real.rpow_le_rpow h0 (hx i hi) hp.le
        _ ≤ D := hs.sum_le_tsum U (fun i _ => Real.rpow_nonneg (h i) _)
    · exact (le_of_not_ge h0).trans (Real.rpow_nonneg (by positivity) _)
  have hinv : 0 < p⁻¹ := inv_pos.mpr hp
  have hseries := (Real.summable_one_div_nat_add_rpow 1 (p⁻¹+1)).mpr (by linarith)
  apply (hseries.mul_left (D^p⁻¹)).of_nonneg_of_le (fun r => div_nonneg (rank_nonneg h hb r) (by positivity))
  intro r
  let d : ℝ := r+1
  have hd : 0 < d := by dsimp [d]; positivity
  have hr := div_le_div_of_nonneg_right (bound r) hd.le
  refine hr.trans_eq ?_
  change (D/d)^p⁻¹/d = D^p⁻¹*(1/|d|^(p⁻¹+1))
  rw [abs_of_pos hd,Real.div_rpow hD hd.le, Real.rpow_add hd,Real.rpow_one]
  ring

theorem square_summable_of_block_power (bound : LocalWeak) (μ : Measure Torus) [IsProbabilityMeasure μ]
    {p : ℝ} (hp : 0 < p) (hs : Summable (fun k => (blockSum μ k)^p)) :
    Summable (fun n : ℤ => ‖fsCoeff μ n‖^2) := by
  have decay : Tendsto (blockSum μ) atTop (𝓝 0) := by
    have ht := (Real.continuous_rpow_const (inv_nonneg.mpr hp.le)).continuousAt
      (x := (0:ℝ))
    have ht' := ht.tendsto.comp hs.tendsto_atTop_zero
    simpa [Function.comp_def, ← Real.rpow_mul (blockSum_nonneg μ _),hp.ne',
      Real.zero_rpow (inv_ne_zero hp.ne')] using ht'
  have hb := decay.bddAbove_range
  have h0 := blockSum_nonneg μ
  have he := (rearranged_summable bound μ _ (rank_nonneg h0 hb) (ranks_control h0 hb)
    (rank_power_harmonic h0 hb hp hs)).1
  apply square_summable_of_collar_tail μ he
  obtain ⟨K,hK⟩ := eventually_atTop.mp (decay.eventually_lt_const (by norm_num : (0:ℝ)<1))
  filter_upwards [eventually_ge_atTop (K+1)] with k hk
  unfold collarSum
  rw [if_neg (by omega : k ≠ 0)]
  exact max_le (hK _ (by omega)).le (max_le (hK _ (by omega)).le (hK _ (by omega)).le)

end Holland.Estimates
