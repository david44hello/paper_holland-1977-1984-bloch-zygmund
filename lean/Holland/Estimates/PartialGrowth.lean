-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Holland.Estimates.BlockEnergy
import Mathlib.Tactic

/-! # Double-logarithmic partial square energy (Proposition 5.4(a)) -/

@[expose] public noncomputable section
namespace Holland.Estimates
open MeasureTheory Set Filter Holland.Paper
open scoped Classical Topology

def blockEnergy (μ : Measure Torus) (k : ℕ) := ∑ n ∈ dyadicBlock k, ‖fsCoeff μ n‖^2

theorem partialEnergy_le_blocks (μ : Measure Torus) (N : ℕ) :
    partialEnergy μ N ≤ ∑ k ∈ Finset.range (Nat.log 2 N+1), blockEnergy μ k := by
  let I := Finset.range (Nat.log 2 N+1)
  let S := (Finset.range N).image Nat.succ
  have hS : S ⊆ I.biUnion dyadicBlock := by
    intro n hn
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hn
    have hj' := Finset.mem_range.mp hj
    exact Finset.mem_biUnion.mpr ⟨Nat.log 2 (j+1),
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (by omega))),succ_mem_block j⟩
  calc
    _ = ∑ n ∈ S, ‖fsCoeff μ n‖^2 := by
      unfold S
      rw [Finset.sum_image (fun _ _ _ _ h => Nat.succ_injective h)] <;> rfl
    _ ≤ ∑ n ∈ I.biUnion dyadicBlock, ‖fsCoeff μ n‖^2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => sq_nonneg _)
    _ = _ := sum_block_union I _

private theorem block_count_le {N : ℕ} (hN : 1 ≤ N) :
    (Nat.log 2 N : ℝ)+1 ≤ Real.logb 2 (2*N) := by
  have hp : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  rw [Real.logb_mul (by norm_num) hp.ne', Real.logb_self_eq_one (by norm_num)]
  have h : (Nat.log 2 N : ℝ) ≤ Real.logb 2 N := by
    simpa only [Nat.cast_ofNat] using Real.natLog_le_logb N 2
  linarith

private theorem lnPlus_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    max 0 (Real.log a) ≤ max 0 (Real.log b) := by
  rcases ha.eq_or_lt with h | h
  · simp [← h]
  · exact max_le_max_left _ (Real.log_le_log h hab)

theorem partial_ceiling (bound : LocalWeak) (μ : Measure Torus) [IsProbabilityMeasure μ]
    (hb : BddAbove (Set.range (blockSum μ))) (N : ℕ) (hN : 1 ≤ N) :
    partialEnergy μ N ≤ 57*blockSup μ + 112*blockSup μ*max 0 (Real.log (blockSup μ*Real.logb 2 (2*N))) := by
  let M := blockSup μ
  have hall (k : ℕ) : blockSum μ k ≤ M := le_csSup hb (Set.mem_range_self k)
  have hM : 0 ≤ M := (blockSum_nonneg μ 0).trans (hall 0)
  rcases hM.eq_or_lt with hz | hp
  · have hz' (j : ℕ) : positiveCoeff μ j = 0 := le_antisymm
      ((positiveCoeff_le_blockSup μ hb j).trans_eq hz.symm) (norm_nonneg _)
    change _ ≤ 57*M+112*M*_
    simp [partialEnergy,hz',hz.symm]
  · let I := Finset.range (Nat.log 2 N+1)
    have hcol (k : ℕ) (_ : k ∈ I) : collarSum μ k ≤ M := by
      unfold collarSum
      apply max_le
      · split_ifs <;> first | exact hM | exact hall _
      · exact max_le (hall _) (hall _)
    have hcount : (I.card:ℝ) ≤ Real.logb 2 (2*N) := by simpa [I] using block_count_le hN
    have logineq := lnPlus_mono (mul_nonneg hp.le (Nat.cast_nonneg I.card))
      (mul_le_mul_of_nonneg_left hcount hp.le)
    exact (partialEnergy_le_blocks μ N).trans ((finite_block_energy bound μ I M hp hcol).trans
      (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left logineq (by positivity))))

private theorem small_tail (bound : LocalWeak) (μ : Measure Torus) [IsProbabilityMeasure μ]
    (hs : Tendsto (blockSum μ) atTop (𝓝 0)) {w : ℝ} (hw : 0 < w) :
    ∃ P : ℝ, ∀ᶠ N : ℕ in atTop, partialEnergy μ N ≤
      P + 57*w + 112*w*max 0 (Real.log (w*Real.logb 2 (2*N))) := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp (hs.eventually_lt_const hw)
  let A := K+1
  let P := ∑ k ∈ Finset.range A, blockEnergy μ k
  refine ⟨P, ?_⟩
  filter_upwards [eventually_ge_atTop (2^A), eventually_ge_atTop 1] with N hN hN'
  let B := Nat.log 2 N+1
  have hAB : A ≤ B := (Nat.le_log_of_pow_le (by decide) hN).trans (Nat.le_succ _)
  let I := Finset.Ico A B
  have hcol (k : ℕ) (hk : k ∈ I) : collarSum μ k ≤ w := by
    have ha : K+1 ≤ k := (Finset.mem_Ico.mp hk).1
    unfold collarSum
    rw [if_neg (by omega : k ≠ 0)]
    exact max_le (hK _ (by omega)).le (max_le (hK _ (by omega)).le (hK _ (by omega)).le)
  have cardle : (I.card:ℝ) ≤ Real.logb 2 (2*N) := by
    calc
      _ ≤ (B:ℝ) := by exact_mod_cast (show I.card ≤ B by simp [I])
      _ ≤ _ := by simpa [B] using block_count_le hN'
  have hlog := lnPlus_mono (mul_nonneg hw.le (Nat.cast_nonneg I.card))
    (mul_le_mul_of_nonneg_left cardle hw.le)
  have htail := finite_block_energy bound μ I w hw hcol
  have split : (∑ k ∈ Finset.range B, blockEnergy μ k) = P + ∑ k ∈ I, blockEnergy μ k :=
    (Finset.sum_range_add_sum_Ico (blockEnergy μ) hAB).symm
  have hfull := partialEnergy_le_blocks μ N
  change _ ≤ ∑ k ∈ Finset.range B, blockEnergy μ k at hfull
  rw [split] at hfull
  change (∑ k ∈ I, blockEnergy μ k) ≤ _ at htail
  linarith [mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 112*w)]

theorem partial_little_o (bound : LocalWeak) (μ : Measure Torus) [IsProbabilityMeasure μ]
    (hs : Tendsto (blockSum μ) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => partialEnergy μ N / Real.log (Real.log (4*N))) atTop (𝓝 0) := by
  let L (N : ℕ) := Real.log (4*N)
  let D (N : ℕ) := Real.log (L N)
  have hl : Tendsto L atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ)<4))
  have hd : Tendsto D atTop atTop := Real.tendsto_log_atTop.comp hl
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let w := min 1 (ε/448)
  have hw : 0 < w := lt_min zero_lt_one (by positivity)
  have hw' : 224*w ≤ ε/2 := by linarith [min_le_right (1:ℝ) (ε/448)]
  obtain ⟨P,hP⟩ := small_tail bound μ hs hw
  have log2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [hP, eventually_ge_atTop 1, hl.eventually_ge_atTop (1/Real.log 2),
    hd.eventually_gt_atTop 0, hd.eventually_gt_atTop ((P+57*w)/(ε/2))] with N hbound hN hL hD hlarge
  have hNr : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hLN : 0 ≤ L N := (one_div_pos.mpr log2pos).le.trans hL
  have hbase : 0 ≤ Real.logb 2 (2*N) := Real.logb_nonneg (by norm_num) (by
    have : (1:ℝ) ≤ N := by exact_mod_cast hN
    linarith)
  have hlogb : w*Real.logb 2 (2*N) ≤ L N ^ 2 := by
    calc
      _ ≤ 1*Real.logb 2 (2*N) := mul_le_mul_of_nonneg_right (min_le_left ..) hbase
      _ ≤ L N / Real.log 2 := by
        rw [one_mul,Real.logb]
        apply div_le_div_of_nonneg_right _ log2pos.le
        exact Real.log_le_log (by positivity) (by linarith : 2*(N:ℝ) ≤ 4*N)
      _ = L N*(1/Real.log 2) := by ring
      _ ≤ _ := by simpa [pow_two] using mul_le_mul_of_nonneg_left hL hLN
  have hh := lnPlus_mono (mul_nonneg hw.le hbase) hlogb
  rw [Real.log_pow] at hh
  have hlim : max 0 (Real.log (w*Real.logb 2 (2*N))) ≤ 2*D N := by
    change _ ≤ max 0 ((2:ℝ)*D N) at hh
    simpa [max_eq_right (by positivity : 0 ≤ 2*D N)] using hh
  have hP' := (div_lt_iff₀ (half_pos hε)).mp hlarge
  have hE : 0 ≤ partialEnergy μ N := Finset.sum_nonneg fun _ _ => sq_nonneg _
  change dist (partialEnergy μ N / D N) 0 < ε
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg hE hD.le),div_lt_iff₀ hD]
  nlinarith only [hbound,hP',mul_le_mul_of_nonneg_left hlim (by positivity : 0 ≤ 112*w),
    mul_le_mul_of_nonneg_right hw' hD.le]

theorem partialGrowth_of_local (bound : LocalWeak) : PartialGrowth := by
  intro μ hμ hb
  letI := hμ
  exact ⟨partial_ceiling bound μ hb, partial_little_o bound μ⟩

end Holland.Estimates
