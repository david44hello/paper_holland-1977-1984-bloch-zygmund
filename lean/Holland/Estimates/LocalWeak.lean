-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Holland.Estimates.PhaseTest
public import Holland.Estimates.LevelCount
import Mathlib.Tactic

/-! # Proposition 5.1 and Theorem 1.3(i) -/

@[expose] public noncomputable section
namespace Holland.Estimates
open MeasureTheory Holland.Paper

open scoped Classical

def heavy (μ : Measure Torus) (δ : ℝ) (k : ℕ) : Finset ℕ :=
  (dyadicBlock k).filter (fun n => δ ≤ ‖fsCoeff μ n‖)

theorem heavy_cost (μ : Measure Torus) (δ : ℝ) (k : ℕ) :
    δ * (heavy μ δ k).card ≤ blockSum μ k := by
  let S := heavy μ δ k
  calc
    _ = ∑ _ ∈ S, δ := by simp [S,mul_comm]
    _ ≤ ∑ n ∈ S, ‖fsCoeff μ n‖ := Finset.sum_le_sum fun _ hn => (Finset.mem_filter.mp hn).2
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..) (fun _ _ _ => norm_nonneg _)

theorem count_residue (μ : Measure Torus) [IsProbabilityMeasure μ] (δ w : ℝ) (hd : 0 < δ)
    (hw : 0 < w) (I : Finset ℕ) (hs : separated I) (hI : ∀ k ∈ I, collarSum μ k ≤ w) :
    (∑ k ∈ I, ((heavy μ δ k).card:ℝ)) < 14*w/δ^2 := by
  let α := δ/(8*w)
  have ha : 0 ≤ α := by dsimp [α]; positivity
  let S := heavy μ δ
  let N (k : ℕ) := ((S k).card : ℝ)
  let c (n : ℕ) := phaseWeight α (fsCoeff μ n)
  let U (k : ℕ) := modes (S k) c
  have hpos (k n : ℕ) (hn : n ∈ S k) : 0 < n := by
    have hn' := Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1
    exact lt_of_lt_of_le (pow_pos (by decide : 0 < 2) _) hn'.1
  have hc (n : ℕ) : ‖c n‖ ≤ α/2 := norm_phaseWeight α ha _
  have hn (k : ℕ) : 0 ≤ N k := Nat.cast_nonneg _
  have size (k : ℕ) : mass (U k) ≤ α*N k := by
    exact (modes_mass _ (hpos k) _ _ (by positivity) (fun n _ => hc n)).trans_eq (by dsimp [N]; ring)
  have small (k : ℕ) (hk : k ∈ I) : mass (U k) ≤ 1/8 := by
    apply (size k).trans
    have hblk : blockSum μ k ≤ collarSum μ k := (le_max_left ..).trans (le_max_right ..)
    have hbound := (heavy_cost μ δ k).trans (hblk.trans (hI k hk))
    change δ*N k ≤ w at hbound
    change δ/(8*w)*N k ≤ 1/8
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ (show 0 < 8*w by positivity)).mpr (by linarith)
  have banded (k : ℕ) (m : ℤ) (hm : m ∈ (U k).coeff.support) : band k m := by
    have h := Finset.mem_Ico.mp (Finset.mem_filter.mp (modes_support _ _ hm)).1
    have hlow : (2:ℕ)^k ≤ m.natAbs := h.1
    have hhi : m.natAbs < 2*2^k := by simpa [pow_succ,Nat.mul_comm] using h.2
    change (2:ℤ)^k ≤ |m| ∧ |m| < 2*2^k
    rw [← Int.natCast_natAbs]
    constructor
    · exact_mod_cast hlow
    · exact_mod_cast hhi
  have peak (k : ℕ) (m : ℤ) : ‖(U k).coeff m‖ ≤ α/2 :=
    modes_peak _ (hpos k) c _ (by positivity) (fun n _ => hc n) m
  have test (k : ℕ) : α*δ*N k ≤ expect μ (U k) := by
    calc
      _ = ∑ _n ∈ S k, α*δ := by simp [N]; ring
      _ ≤ ∑ n ∈ S k, α*‖fsCoeff μ n‖ := Finset.sum_le_sum fun _ h =>
        mul_le_mul_of_nonneg_left (Finset.mem_filter.mp h).2 ha
      _ = _ := (expect_phase_modes μ α (S k)).symm
  have bound := defect_lower μ U N α δ w ha hw.le I hs (fun k _ => banded k) small
    (fun k _ => peak k) (fun k _ => size k) (fun k _ => hn k) (fun k _ => test k)
    (fun k hk s hsub => (collar_budget μ k s hsub).trans (by linarith [hI k hk]))
  have positive := expect_defect_lt_one μ U I (fun k x => (evaluate x (U k)).re)
    (fun k _ => evaluate_modes_real (S k) c)
    (fun k hk x => (Complex.re_le_norm _).trans ((norm_evaluate_le _ _).trans (small k hk)))
  exact residue_count μ U N δ w hd hw I bound positive

theorem localWeak : LocalWeak := by
  apply localWeak_of_finite
  intro μ hμ I w δ hw hd hI
  letI := hμ
  let S := heavy μ δ
  let N (k : ℕ) := ((S k).card:ℝ)
  have seteq : level μ (I : Set ℕ) δ = (I.biUnion S : Set ℕ) := by
    ext n
    constructor
    · rintro ⟨⟨k,hk,hn⟩,hd'⟩
      exact Finset.mem_biUnion.mpr ⟨k,hk,Finset.mem_filter.mpr ⟨hn,hd'⟩⟩
    · intro h
      obtain ⟨k,hk,hn⟩ := Finset.mem_biUnion.mp h
      exact ⟨⟨k,hk,(Finset.mem_filter.mp hn).1⟩,(Finset.mem_filter.mp hn).2⟩
  rw [seteq, Set.ncard_coe_finset]
  have hunion : (I.biUnion S).card ≤ ∑ k ∈ I, (S k).card := Finset.card_biUnion_le
  have hc : ((I.biUnion S).card:ℝ) ≤ ∑ k ∈ I, N k := by
    dsimp only [N]
    rw [← Nat.cast_sum]
    exact Nat.cast_le.mpr hunion
  apply hc.trans_lt
  let J (a : ℕ) := I.filter (fun k => k%4 = a)
  have hJ (a : ℕ) : separated (J a) := separated_of_residue _ a (fun _ hk => (Finset.mem_filter.mp hk).2)
  have count (a : ℕ) : ∑ k ∈ J a, N k < 14*w/δ^2 :=
    count_residue μ δ w hd hw (J a) (hJ a) (fun k hk => hI k (Finset.mem_filter.mp hk).1)
  have he : ∑ a ∈ Finset.range 4, ∑ k ∈ J a, N k = ∑ k ∈ I, N k :=
    Finset.sum_fiberwise_of_maps_to (fun k _ => Finset.mem_range.mpr (Nat.mod_lt k (by decide : 0 < 4))) N
  rw [← he]
  exact (Finset.sum_lt_sum_of_nonempty (by decide : (Finset.range 4).Nonempty)
    (fun a _ => count a)).trans_eq (by simp; ring)

end Holland.Estimates
