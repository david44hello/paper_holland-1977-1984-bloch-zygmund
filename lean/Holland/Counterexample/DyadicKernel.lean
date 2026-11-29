-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic

/-! # Uniform dyadic kernel estimates and vanishing block weights -/

@[expose] public noncomputable section

namespace Holland.Counterexample

open Filter
open scoped Topology

def dyadicKernel (h : ℝ) (k : ℕ) : ℝ := min ((2:ℝ)^k * h) (((2:ℝ)^k * h)⁻¹)

theorem dyadicKernel_nonneg {h : ℝ} (hh : 0 ≤ h) (k : ℕ) : 0 ≤ dyadicKernel h k := by
  apply le_min <;> positivity

theorem dyadicKernel_summable {h : ℝ} (hh : 0 < h) : Summable (dyadicKernel h) := by
  apply Summable.of_nonneg_of_le (dyadicKernel_nonneg hh.le)
    (f := fun k : ℕ => h⁻¹*(1/2:ℝ)^k) _ (summable_geometric_two.mul_left _)
  intro k
  calc
    _ ≤ ((2:ℝ)^k * h)⁻¹ := min_le_right _ _
    _ = _ := by simp [one_div, mul_comm, inv_pow]

private theorem dyadic_prefix (h : ℝ) (m : ℕ) :
    (∑ i ∈ Finset.range m, (2:ℝ)^i*h) = ((2:ℝ)^m-1)*h := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring

theorem dyadicKernel_sum_le_four {h : ℝ} (hh : 0 < h) : ∑' k, dyadicKernel h k ≤ 4 := by
  have cut : ∃ m : ℕ, 1 ≤ (2:ℝ)^m*h ∧ ((2:ℝ)^m-1)*h ≤ 2 := by
    by_cases hg : 1 ≤ h
    · exact ⟨0,by simpa,by simp⟩
    obtain ⟨k,hl,hu⟩ := exists_nat_pow_near ((one_le_inv₀ hh).mpr (by linarith)) (by norm_num : 1 < (2:ℝ))
    refine ⟨k+1, ?_, ?_⟩
    · have H : 1 < (2:ℝ)^(k+1)*h := (div_lt_iff₀ hh).mp (by simpa [one_div] using hu)
      exact H.le
    · have H : (2:ℝ)^k*h ≤ 1 := (le_div_iff₀ hh).mp (by simpa [one_div] using hl)
      rw [pow_succ]
      nlinarith
  obtain ⟨m,low,high⟩ := cut
  have hs := dyadicKernel_summable hh
  rw [← hs.sum_add_tsum_nat_add m]
  have hfront : (∑ i ∈ Finset.range m, dyadicKernel h i) ≤ 2 := by
    refine (Finset.sum_le_sum fun i _ => min_le_left _ _).trans ?_
    rwa [dyadic_prefix]
  have htail : (∑' i, dyadicKernel h (i+m)) ≤ 2 := by
    rw [← tsum_geometric_two]
    refine ((summable_nat_add_iff m).2 hs).tsum_le_tsum (fun i => ?_) summable_geometric_two
    refine (min_le_right _ _).trans ?_
    have he : (2:ℝ)^i ≤ 2^(i+m)*h := by
      rw [pow_add, mul_assoc]
      exact le_mul_of_one_le_right (by positivity) low
    simpa [one_div,inv_pow] using inv_anti₀ (show 0 < (2:ℝ)^i by positivity) he
  linarith

theorem weightedKernel_summable {h : ℝ} (hh : 0 < h) {b : ℕ → ℝ} {B : ℝ}
    (hb : ∀ k, 0 ≤ b k) (hB : ∀ k, b k ≤ B) :
    Summable (fun k => b k * dyadicKernel h k) :=
  Summable.of_nonneg_of_le (fun k => mul_nonneg (hb k) (dyadicKernel_nonneg hh.le k))
    (fun k => mul_le_mul_of_nonneg_right (hB k) (dyadicKernel_nonneg hh.le k))
    ((dyadicKernel_summable hh).mul_left B)

theorem weightedKernel_le {h : ℝ} (hh : 0 < h) {b : ℕ → ℝ} {B : ℝ}
    (hb : ∀ k, 0 ≤ b k) (hB : ∀ k, b k ≤ B) :
    (∑' k, b k * dyadicKernel h k) ≤ 4*B := by
  have pos := (hb 0).trans (hB 0)
  calc
    _ ≤ ∑' k, B * dyadicKernel h k := (weightedKernel_summable hh hb hB).tsum_le_tsum
      (fun k => mul_le_mul_of_nonneg_right (hB k) (dyadicKernel_nonneg hh.le k))
      ((dyadicKernel_summable hh).mul_left B)
    _ ≤ _ := by rw [tsum_mul_left]; nlinarith [mul_le_mul_of_nonneg_left (dyadicKernel_sum_le_four hh) pos]

/-- Vanishing block weights give a uniform small bound for all sufficiently small h. -/
theorem weightedKernel_small {b : ℕ → ℝ} {B : ℝ} (hb : ∀ k, 0 ≤ b k)
    (hB : ∀ k, b k ≤ B) (ht : Tendsto b atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, 0 < h → h < δ → (∑' k, b k * dyadicKernel h k) < ε := by
  have hev := ht.eventually_lt_const (show (0:ℝ) < ε/8 by positivity)
  obtain ⟨N,hN⟩ := eventually_atTop.mp hev
  let A := ∑ i ∈ Finset.range N, b i * (2:ℝ)^i
  have hA : 0 ≤ A := Finset.sum_nonneg fun i _ => mul_nonneg (hb i) (by positivity)
  refine ⟨ε/(2*(A+1)), by positivity, ?_⟩
  intro h hh hd
  rw [← (weightedKernel_summable hh hb hB).sum_add_tsum_nat_add N]
  have hpre : (∑ i ∈ Finset.range N, b i * dyadicKernel h i) ≤ A*h := by
    rw [show A*h = ∑ i ∈ Finset.range N, (b i*(2:ℝ)^i)*h by rw [← Finset.sum_mul]]
    exact Finset.sum_le_sum fun i _ => by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (min_le_left _ _) (hb i)
  have hs := dyadicKernel_summable hh
  have ht' : (∑' i, b (i+N)*dyadicKernel h (i+N)) ≤ (ε/8)*4 := by
    calc
      _ ≤ ∑' i, (ε/8)*dyadicKernel h (i+N) :=
        ((summable_nat_add_iff N).2 (weightedKernel_summable hh hb hB)).tsum_le_tsum
          (fun i => mul_le_mul_of_nonneg_right (hN _ (by omega)).le (dyadicKernel_nonneg hh.le _))
          (((summable_nat_add_iff N).2 hs).mul_left _)
      _ ≤ _ := by
        rw [tsum_mul_left]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        calc
          _ ≤ ∑' i, dyadicKernel h i := by
            rw [← hs.sum_add_tsum_nat_add N]
            exact le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => dyadicKernel_nonneg hh.le i)
          _ ≤ _ := dyadicKernel_sum_le_four hh
  have hden := (lt_div_iff₀ (show (0:ℝ) < 2*(A+1) by positivity)).mp hd
  nlinarith

end Holland.Counterexample
