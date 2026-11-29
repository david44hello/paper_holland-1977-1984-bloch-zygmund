-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Holland.Counterexample.Bloch
import Mathlib.Tactic

/-! # The scalar dyadic series in Lemma 2.1(b), equation (3) -/

@[expose] public noncomputable section
namespace Holland.Estimates.BlochDyadicSeries

/-- The positive scalar multiplying the kth block sum. -/
def weight (r : ℝ) (k : ℕ) : ℝ := (2:ℝ)^(k+1) * r^(2^k-1 : ℕ)

private theorem weight_nonneg {r : ℝ} (hr : 0 ≤ r) (k : ℕ) : 0 ≤ weight r k := by
  unfold weight
  positivity

/-- Charge each term after the first to the preceding disjoint geometric block. -/
private theorem block_bound {r : ℝ} (hr : 0 ≤ r) (h1 : r < 1) (k : ℕ) :
    weight r (k+1) * (1-r) ≤ 4*(r^(2^k : ℕ) - r^(2^(k+1) : ℕ)) := by
  let n : ℕ := 2^k
  have hn : 0 < n := pow_pos (by decide) _
  have sum_lower : (n:ℝ)*r^(n-1) ≤ ∑ i ∈ Finset.range n, r^i := by
    calc
      _ = ∑ _i ∈ Finset.range n, r^(n-1) := by simp
      _ ≤ _ := Finset.sum_le_sum fun i hi =>
        pow_le_pow_of_le_one hr h1.le (by have := Finset.mem_range.mp hi; omega)
  have diff := mul_le_mul_of_nonneg_right sum_lower (sub_nonneg.mpr h1.le)
  rw [geom_sum_mul_neg] at diff
  have hncast : (2:ℝ)^(k+1+1) = 4*(n:ℝ) := by simp [n,pow_succ]; ring
  have hd : 2^(k+1) = n+n := by simp [n,pow_succ,Nat.mul_two]
  have hd' : 2^(k+1)-1 = n+(n-1) := by omega
  unfold weight
  rw [hncast,hd',hd,pow_add,pow_add]
  nlinarith [mul_le_mul_of_nonneg_left diff (pow_nonneg hr n)]

private theorem tail {r : ℝ} (hr : 0 ≤ r) (h1 : r < 1) (m : ℕ) :
    Summable (fun k : ℕ => weight r (k+(m+1))) ∧
    (∑' k : ℕ, weight r (k+(m+1))) ≤ 4*r^(2^m : ℕ)/(1-r) := by
  have finite_bound (N : ℕ) :
      (∑ k ∈ Finset.range N, weight r (k+(m+1))) * (1-r) ≤
      4*(r^(2^m : ℕ)-r^(2^(N+m) : ℕ)) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ,add_mul,Nat.succ_add]
      have hb := block_bound hr h1 (N+m)
      simp only [Nat.succ_eq_add_one, Nat.add_assoc] at hb ⊢
      linarith
  have limit (N : ℕ) : ∑ k ∈ Finset.range N, weight r (k+(m+1)) ≤ 4*r^(2^m : ℕ)/(1-r) := by
    apply (le_div_iff₀ (sub_pos.mpr h1)).2
    linarith [finite_bound N, pow_nonneg hr (2^(N+m) : ℕ)]
  have hs := summable_of_sum_range_le (fun k => weight_nonneg hr (k+(m+1))) limit
  exact ⟨hs,hs.tsum_le_of_sum_range_le limit⟩

theorem summable {r : ℝ} (hr : 0 ≤ r) (h1 : r < 1) : Summable (weight r) :=
  (summable_nat_add_iff 1).1 (tail hr h1 0).1

/-- The small-radius bound is strict even at r=1/2. Keeping the first three
terms explicit gives 11/2 as a uniform bound on the entire closed interval. -/
theorem small_radius {r : ℝ} (hr : 0 ≤ r) (hhalf : r ≤ 1/2) :
    (∑' k, weight r k) < 6 := by
  have half_lt : (1/2:ℝ) < 1 := by norm_num
  have hs := summable hr (hhalf.trans_lt half_lt)
  have hs' := summable (by norm_num : (0:ℝ) ≤ 1/2) half_lt
  have hmono : (∑' k, weight r k) ≤ ∑' k, weight (1/2) k :=
    hs.tsum_le_tsum (fun k => mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hr hhalf _) (by positivity)) hs'
  apply lt_of_le_of_lt hmono
  rw [← hs'.sum_add_tsum_nat_add 3]
  have htail := (tail (by norm_num : (0:ℝ) ≤ 1/2) half_lt 2).2
  have htail' : (∑' k : ℕ, weight (1/2) (k+3)) ≤ 1/2 := by norm_num at htail ⊢; exact htail
  have first : (∑ k ∈ Finset.range 3, weight (1/2) k) = 5 := by
    norm_num [Finset.sum_range_succ,weight]
  linarith

/-- The geometric block comparison gives the paper's upper bound for
1/2 ≤ r < 1 and also applies to all smaller nonnegative r. -/
theorem upper_radius {r : ℝ} (hr : 0 ≤ r) (h1 : r < 1) :
    (∑' k, weight r k) ≤ 10/(1-r) := by
  have hs := summable hr h1
  rw [← hs.sum_add_tsum_nat_add 1]
  have htail := (tail hr h1 0).2
  simp only [pow_zero,pow_one] at htail
  simp only [Finset.sum_range_one]
  have hz : weight r 0 = 2 := by simp [weight]
  rw [hz]
  apply (le_div_iff₀ (sub_pos.mpr h1)).2
  have hb := (le_div_iff₀ (sub_pos.mpr h1)).1 htail
  nlinarith

open MeasureTheory Holland.Counterexample

private def term (μ : Measure Torus) (z : ℂ) (n : ℕ) :=
  (if n=0 then 1 else 2*fsCoeff μ n) * ((n:ℂ)*z^(n-1))

private theorem derivative_sum (μ : Measure Torus) [IsProbabilityMeasure μ]
    {z : ℂ} (hz : z ∈ disc) : deriv (herglotz μ) z = ∑' n, term μ z n := by
  apply (taylor_hasDerivAt (herglotz_taylor μ) (B := 2) _ hz).deriv
  intro n
  split
  · norm_num
  · rw [norm_mul]
    norm_num
    exact norm_fsCoeff_le_one μ n

private theorem block_majorant (μ : Measure Torus) [IsProbabilityMeasure μ]
    {B : ℝ} (hB : ∀ k, blockSum μ k ≤ B) {z : ℂ} (hz : z ∈ disc) :
    Summable (fun n => ‖term μ z n‖) ∧
      ∑' n, ‖term μ z n‖ ≤ ∑' k, 2*(blockSum μ k * weight ‖z‖ k) := by
  have hr : ‖z‖ < 1 := by simpa [disc] using hz
  have hw := summable (norm_nonneg z) hr
  have weighted : Summable (fun k => blockSum μ k * weight ‖z‖ k) :=
    Summable.of_nonneg_of_le
      (fun k => mul_nonneg (blockSum_nonneg μ k) (weight_nonneg (norm_nonneg z) k))
      (fun k => mul_le_mul_of_nonneg_right (hB k) (weight_nonneg (norm_nonneg z) k))
      (hw.mul_left B)
  apply sum_from_block_bounds (fun _ => norm_nonneg _) (by simp [term]) (weighted.mul_left 2)
  intro k
  calc
    _ ≤ (2*weight ‖z‖ k)*∑ n ∈ dyadicBlock k, ‖fsCoeff μ n‖ := by
      apply compare_block
      intro n hn
      obtain ⟨lo,hi⟩ := Finset.mem_Ico.mp hn
      have pos : (0:ℕ) < 2^k := by positivity
      have ne : n ≠ 0 := by omega
      have hpow := pow_le_pow_of_le_one (norm_nonneg z) hr.le (Nat.sub_le_sub_right lo 1)
      have hcast : (n:ℝ) ≤ (2:ℝ)^(k+1) := by exact_mod_cast hi.le
      have hprod := mul_le_mul hcast hpow (pow_nonneg (norm_nonneg z) _) (by positivity)
      simp only [term,ne,ite_false,norm_mul,Complex.norm_natCast,norm_pow]
      rw [show ‖(2:ℂ)‖ = (2:ℝ) by norm_num]
      unfold weight
      nlinarith [mul_le_mul_of_nonneg_left hprod (norm_nonneg (fsCoeff μ n))]
    _ = _ := by unfold blockSum; ring

/-- Equation (3) for the derivative at each point of the disk. -/
theorem bloch_dyadic (μ : Measure Torus) [IsProbabilityMeasure μ]
    {B : ℝ} (hB : ∀ k, blockSum μ k ≤ B) {z : ℂ} (hz : z ∈ disc) :
    blochWeight (herglotz μ) z ≤ 4*(1-‖z‖)*∑' k, blockSum μ k * weight ‖z‖ k := by
  obtain ⟨hs,h⟩ := block_majorant μ hB hz
  have hr : ‖z‖ < 1 := by simpa [disc] using hz
  have hd := (norm_tsum_le_tsum_norm hs).trans h
  rw [← derivative_sum μ hz,tsum_mul_left] at hd
  have hscale : 0 ≤ 1-‖z‖^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hr.le) (show 0 ≤ 1+‖z‖ by positivity)]
  have hle : 1-‖z‖^2 ≤ 2*(1-‖z‖) := by nlinarith [sq_nonneg (1-‖z‖)]
  have hsum : 0 ≤ ∑' k, blockSum μ k * weight ‖z‖ k := tsum_nonneg (fun k => mul_nonneg (blockSum_nonneg μ k) (weight_nonneg (norm_nonneg z) k))
  unfold blochWeight
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left hd hscale
    _ ≤ _ := (mul_le_mul_of_nonneg_right hle (mul_nonneg (by norm_num) hsum)).trans_eq (by ring)

/-- For nonnegative Taylor coefficients the upper bound on a circle is
attained at the positive real radius; the case of radius zero is included. -/
theorem radial_maximum (μ : Measure Torus) [IsProbabilityMeasure μ] (hc : NonnegCoefficients μ)
    {B : ℝ} (hB : ∀ k, blockSum μ k ≤ B) {z : ℂ} (hz : z ∈ disc) :
    ‖deriv (herglotz μ) z‖ ≤ ‖deriv (herglotz μ) (‖z‖:ℂ)‖ := by
  have hr : ‖z‖ < 1 := by simpa [disc] using hz
  have hzr : (‖z‖:ℂ) ∈ disc := by simpa [disc,abs_of_nonneg (norm_nonneg z)] using hr
  have hterm (n : ℕ) : term μ (‖z‖:ℂ) n = (‖term μ z n‖:ℂ) := by
    by_cases hn : n=0
    · simp [hn,term]
    have hre : ((fsCoeff μ n).re:ℂ) = fsCoeff μ n :=
      Complex.ext rfl (by simpa using (hc n).1.symm)
    have hnorm : ‖fsCoeff μ n‖ = (fsCoeff μ n).re := by
      conv_lhs => rw [← hre, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hc n).2]
    simp [term,hn,norm_pow,hnorm,hre]
  rw [derivative_sum μ hz,derivative_sum μ hzr]
  simp_rw [hterm]
  rw [← Complex.ofReal_tsum,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (tsum_nonneg (fun _ => norm_nonneg _))]
  exact norm_tsum_le_tsum_norm (block_majorant μ hB hz).1

end Holland.Estimates.BlochDyadicSeries
