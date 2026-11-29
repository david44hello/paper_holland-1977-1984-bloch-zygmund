-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Holland.Estimates.PartialGrowth
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! # Vanishing symmetric Cesàro mean of the Fourier square energy

The argument depends only on conjugate symmetry and the positive dyadic
block bound, so it also applies to the coefficients of finite signed measures.
-/

@[expose] public noncomputable section

namespace Holland.Counterexample.CesaroEnergy

open Filter
open scoped Topology

def blocks (c : ℤ → ℂ) (k : ℕ) := ∑ n ∈ dyadicBlock k, ‖c n‖

theorem block_sq (c : ℤ → ℂ) (k : ℕ) :
    ∑ n ∈ dyadicBlock k, ‖c n‖^2 ≤ blocks c k ^ 2 :=
  Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _

theorem dyadic_partial (c : ℤ → ℂ) {B : ℝ} (h : ∀ k, blocks c k ≤ B) (K : ℕ) :
    ∑ n ∈ Finset.Ico 1 (2^K : ℕ), ‖c n‖^2 ≤ (K:ℝ)*B^2 := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [← Finset.sum_Ico_consecutive _ (one_le_pow₀ (by decide : (1:ℕ) ≤ 2) : 1 ≤ 2^K)
      (pow_le_pow_right₀ (by decide : (1:ℕ) ≤ 2) K.le_succ)]
    have hh := (block_sq c K).trans (pow_le_pow_left₀ (Finset.sum_nonneg fun n _ => norm_nonneg _) (h K) 2)
    change (∑ n ∈ Finset.Ico (2^K : ℕ) (2^(K+1)), ‖c n‖^2) ≤ B^2 at hh
    rw [Nat.cast_succ, add_mul, one_mul]
    exact add_le_add ih hh

theorem positive_partial (c : ℤ → ℂ) {B : ℝ} (h : ∀ k, blocks c k ≤ B) (N : ℕ) :
    (∑ j ∈ Finset.range N, ‖c ((j+1:ℕ):ℤ)‖^2) ≤ ((Nat.log 2 N : ℝ)+1)*B^2 := by
  let K := Nat.log 2 N+1
  have hn : N < 2^K := Nat.lt_pow_succ_log_self (by decide) _
  have hs : (Finset.range N).image Nat.succ ⊆ Finset.Ico 1 (2^K) := by
    intro n hm
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hm
    exact Finset.mem_Ico.mpr ⟨by omega,by have := Finset.mem_range.mp hj; omega⟩
  have hh := dyadic_partial c h K
  have he : (∑ n ∈ (Finset.range N).image Nat.succ, ‖c n‖^2) = ∑ j ∈ Finset.range N, ‖c ((j+1:ℕ):ℤ)‖^2 := by
    rw [Finset.sum_image (fun _ _ _ _ he => Nat.succ_injective he)]
  rw [← he]
  refine (Finset.sum_le_sum_of_subset_of_nonneg hs (fun n _ _ => sq_nonneg _)).trans ?_
  simpa only [K,Nat.cast_succ] using hh

theorem symmetric_sum (c : ℤ → ℂ) (h : ∀ n : ℤ, ‖c (-n)‖ = ‖c n‖) (N : ℕ) :
    ∑ j ∈ Finset.Icc (-(N:ℤ)) (N:ℤ), ‖c j‖^2 =
      ‖c 0‖^2 + 2 * ∑ j ∈ Finset.range N, ‖c ((j+1:ℕ):ℤ)‖^2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.cast_succ,Finset.sum_range_succ]
    have hs : Finset.Icc (-((N:ℤ)+1)) ((N:ℤ)+1) =
        insert (-((N:ℤ)+1)) (insert ((N:ℤ)+1) (Finset.Icc (-(N:ℤ)) (N:ℤ))) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hs,Finset.sum_insert (by simp only [Finset.mem_insert,Finset.mem_Icc]; omega),
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),h,ih,Nat.cast_succ]
    ring

theorem symmetric_bound (c : ℤ → ℂ) (hs : ∀ n : ℤ, ‖c (-n)‖ = ‖c n‖) {B : ℝ}
    (h : ∀ k, blocks c k ≤ B) (N : ℕ) :
    ∑ j ∈ Finset.Icc (-(N:ℤ)) (N:ℤ), ‖c j‖^2 ≤ ‖c 0‖^2 + 2*(Real.logb 2 N+1)*B^2 := by
  rw [symmetric_sum c hs]
  have hl : (Nat.log 2 N : ℝ) ≤ Real.logb 2 N := by simpa only [Nat.cast_ofNat] using Real.natLog_le_logb N 2
  nlinarith [positive_partial c h N, mul_le_mul_of_nonneg_right hl (sq_nonneg B)]

theorem symmetric_mean_tendsto (c : ℤ → ℂ) (hs : ∀ n : ℤ, ‖c (-n)‖ = ‖c n‖) {B : ℝ}
    (h : ∀ k, blocks c k ≤ B) :
    Tendsto (fun N : ℕ => (∑ j ∈ Finset.Icc (-(N:ℤ)) (N:ℤ), ‖c j‖^2)/(2*N+1:ℝ)) atTop (𝓝 0) := by
  have ht : Tendsto (fun N : ℕ => Real.log (N:ℝ)/(N:ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  let A := ‖c 0‖^2+2*B^2
  let D := 2*B^2/Real.log 2
  have hu : Tendsto (fun N : ℕ => A/N+D*(Real.log N/N)) atTop (𝓝 0) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat A).add (ht.const_mul D)
  apply squeeze_zero' (Eventually.of_forall (fun N => by positivity)) _ hu
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hn : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hsum : 0 ≤ ∑ j ∈ Finset.Icc (-(N:ℤ)) (N:ℤ), ‖c j‖^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc
    _ ≤ (∑ j ∈ Finset.Icc (-(N:ℤ)) (N:ℤ), ‖c j‖^2)/(N:ℝ) :=
      div_le_div_of_nonneg_left hsum hn (by linarith)
    _ ≤ (‖c 0‖^2 + 2*(Real.logb 2 N+1)*B^2)/(N:ℝ) :=
      div_le_div_of_nonneg_right (symmetric_bound c hs h N) hn.le
    _ = _ := by unfold A D Real.logb; ring

end Holland.Counterexample.CesaroEnergy
