-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Holland.Counterexample.Bloch
public import Holland.Paper.Claims
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-! # Lemma 2.1(b): the converse radial estimate

At radius 1−1/(4·2ᵏ), Bernoulli's inequality bounds every derivative
weight on the kth block below by 2/5. Nonnegativity makes the finite
block a lower bound for the full radial derivative.
-/

@[expose] public noncomputable section

namespace Holland.Counterexample.BlochConverse

open MeasureTheory Filter Set
open scoped Topology

def sampleRadius (k : ℕ) : ℝ := 1 - 1/(4*2^k)

theorem sample_bounds (k : ℕ) : 3/4 ≤ sampleRadius k ∧ sampleRadius k < 1 := by
  have h : (1:ℝ) ≤ 2^k := one_le_pow₀ (by norm_num)
  have hp : 0 < 4*(2:ℝ)^k := by positivity
  constructor
  · unfold sampleRadius
    have h' : 1/(4*(2:ℝ)^k) ≤ 1/4 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  · unfold sampleRadius
    linarith [one_div_pos.mpr hp]

theorem sample_tendsto : Tendsto sampleRadius atTop (𝓝 1) := by
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num)).const_mul (1/4:ℝ)
  have h' : Tendsto (fun k : ℕ => 1/(4*2^k : ℝ)) atTop (𝓝 0) := by
    simpa only [one_div, mul_inv_rev, inv_pow, mul_zero, zero_mul, mul_comm] using ht
  change Tendsto (fun k : ℕ => 1 - 1/(4*(2:ℝ)^k)) atTop (𝓝 1)
  simpa only [sub_zero] using (tendsto_const_nhds (x := (1:ℝ))).sub h'

theorem member_weight {k n : ℕ} (hn : n ∈ dyadicBlock k) :
    2/5 ≤ (1-(sampleRadius k)^2) * (2*(n:ℝ)*(sampleRadius k)^(n-1)) := by
  let r := sampleRadius k
  let N : ℝ := 2^k
  have hN : 0 < N := by unfold N; positivity
  have hN₁ : 1 ≤ N := one_le_pow₀ (by norm_num)
  have hrr := sample_bounds k
  have hr : 3/4 ≤ r := hrr.1
  have hr1 : r < 1 := hrr.2
  obtain ⟨hlo,hhi⟩ := Finset.mem_Ico.mp hn
  have hl : N ≤ (n:ℝ) := by dsimp [N]; exact_mod_cast hlo
  have hu : (n:ℝ) < 2*N := by dsimp [N]; rw [pow_succ] at hhi; exact_mod_cast (by omega : n < 2*2^k)
  have he : (1-r)*N = 1/4 := by dsimp [r,sampleRadius,N]; field_simp; ring
  have hp : 1/2 ≤ r^(n-1) := by
    have hh := one_add_mul_sub_le_pow (by linarith : -1 ≤ r) (n-1)
    have hsub : ((n-1:ℕ):ℝ) ≤ (n:ℝ) := by exact_mod_cast Nat.sub_le n 1
    have := mul_le_mul_of_nonneg_right (hsub.trans hu.le) (sub_nonneg.mpr hr1.le)
    nlinarith
  change 2/5 ≤ (1-r^2)*(2*(n:ℝ)*r^(n-1))
  have h₁ := mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hr1.le)
  have h₂ := mul_le_mul_of_nonneg_left hp (by linarith : 0 ≤ 1+r)
  have h₃ := mul_le_mul_of_nonneg_right h₁ (by positivity [show 0 ≤1+r by linarith, show 0 ≤ r^(n-1) by linarith] : 0 ≤ (1+r)*r^(n-1))
  nlinarith

private def derivativeTerm (μ : Measure Torus) (r : ℝ) (n : ℕ) : ℝ :=
    (fsCoeff μ n).re * (2*(n:ℝ)*r^(n-1))

private theorem derivative_nonneg (μ : Measure Torus) (hc : NonnegCoefficients μ)
    {r : ℝ} (hr : 0 ≤ r) (n : ℕ) : 0 ≤ derivativeTerm μ r n := by
  unfold derivativeTerm
  positivity [(hc n).2]

private theorem derivative_summable (μ : Measure Torus) [IsProbabilityMeasure μ]
    (hc : NonnegCoefficients μ) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    Summable (derivativeTerm μ r) := by
  have hs := (summable_pow_mul_geometric_of_norm_lt_one 1
    (show ‖r‖ < 1 by rwa [Real.norm_eq_abs, abs_of_pos hr])).mul_left (2/r)
  apply Summable.of_nonneg_of_le (derivative_nonneg μ hc hr.le) _ hs
  intro n
  have h := (Complex.re_le_norm (fsCoeff μ n)).trans (Estimates.norm_fsCoeff_le_one μ n)
  cases n with
  | zero => simp [derivativeTerm]
  | succ n =>
    simp only [derivativeTerm, Nat.succ_sub_one, pow_one, pow_succ]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ 2*((n+1:ℕ):ℝ)*r^n*r)]

private theorem real_derivative (μ : Measure Torus) [IsProbabilityMeasure μ]
    (hc : NonnegCoefficients μ) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    ‖deriv (herglotz μ) (r:ℂ)‖ = ∑' n, derivativeTerm μ r n := by
  have hz : (r:ℂ) ∈ disc := by simpa [disc, abs_of_pos hr] using hr1
  have hb (n : ℕ) : ‖(if n=0 then 1 else 2*fsCoeff μ n : ℂ)‖ ≤ 2 := by
    split
    · norm_num
    · rw [norm_mul]
      norm_num
      exact Estimates.norm_fsCoeff_le_one μ n
  have hd := (taylor_hasDerivAt (herglotz_taylor μ) hb hz).deriv
  have hc' (n : ℕ) : ((fsCoeff μ n).re : ℂ) = fsCoeff μ n := Complex.ext rfl (by simpa using (hc n).1.symm)
  have hterm (n : ℕ) : (if n=0 then 1 else 2*fsCoeff μ n : ℂ) * ((n:ℂ)*(r:ℂ)^(n-1)) =
      (derivativeTerm μ r n : ℂ) := by
    cases n with
    | zero => simp [derivativeTerm]
    | succ n =>
      simp only [Nat.succ_ne_zero, if_false, derivativeTerm, Complex.ofReal_mul,
        Complex.ofReal_ofNat, Complex.ofReal_natCast, Complex.ofReal_pow, hc']
      ring
  rw [hd]
  simp_rw [hterm]
  rw [← Complex.ofReal_tsum, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (tsum_nonneg (derivative_nonneg μ hc hr.le))]

theorem sample_lower (μ : Measure Torus) [IsProbabilityMeasure μ] (hc : NonnegCoefficients μ) (k : ℕ) :
    (2/5) * blockSum μ k ≤ blochWeight (herglotz μ) (sampleRadius k : ℂ) := by
  let r := sampleRadius k
  have hr := (sample_bounds k).1
  have hp : 0 < r := by change 0 < sampleRadius k; linarith
  have hr1 : r < 1 := (sample_bounds k).2
  have hpos : 0 ≤ 1-r^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hr1.le) (show 0 ≤ 1+r by linarith)]
  change 2/5 * blockSum μ k ≤ (1-‖(r:ℂ)‖^2)*‖deriv (herglotz μ) (r:ℂ)‖
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp, real_derivative μ hc hp hr1, blockSum, Finset.mul_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    ((derivative_summable μ hc hp hr1).sum_le_tsum (dyadicBlock k) fun n _ => derivative_nonneg μ hc hp.le n) hpos)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n hn
  have he : ((fsCoeff μ n).re : ℂ) = fsCoeff μ n := Complex.ext rfl (by simpa using (hc n).1.symm)
  rw [← he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hc n).2]
  have h := mul_le_mul_of_nonneg_right (member_weight hn) (hc n).2
  dsimp only [derivativeTerm,r] at *
  nlinarith

theorem sample_mem (k : ℕ) : (sampleRadius k : ℂ) ∈ disc := by
  have hp : 0 < sampleRadius k := by linarith [(sample_bounds k).1]
  simpa [disc, abs_of_pos hp] using (sample_bounds k).2

theorem block_le_seminorm (μ : Measure Torus) [IsProbabilityMeasure μ] (hc : NonnegCoefficients μ)
    (hF : Bloch (herglotz μ)) (k : ℕ) : blockSum μ k ≤ Real.exp 1 * blochSemi (herglotz μ) := by
  have hb := sample_lower μ hc k
  have hu : blochWeight (herglotz μ) (sampleRadius k : ℂ) ≤ blochSemi (herglotz μ) :=
    le_csSup hF.2 ⟨_,sample_mem k,rfl⟩
  have hpos := blockSum_nonneg μ k
  have hnon : 0 ≤ blochSemi (herglotz μ) := by linarith
  calc
    _ ≤ (5/2)*blochSemi (herglotz μ) := by linarith
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [Real.exp_one_gt_d9]) hnon

theorem bloch_iff (μ : Measure Torus) [IsProbabilityMeasure μ] (hc : NonnegCoefficients μ) :
    Bloch (herglotz μ) ↔ BddAbove (range (blockSum μ)) := by
  constructor
  · intro hf
    exact ⟨_,fun _ ⟨k,hk⟩ => hk ▸ block_le_seminorm μ hc hf k⟩
  · rintro ⟨B,hB⟩
    exact bloch_of_bounded_blocks μ (fun k => hB ⟨k,rfl⟩)

theorem seminorm_bounds (μ : Measure Torus) [IsProbabilityMeasure μ] (hc : NonnegCoefficients μ)
    (hB : BddAbove (range (blockSum μ))) :
    (1/40)*blochSemi (herglotz μ) ≤ Paper.blockSup μ ∧
      Paper.blockSup μ ≤ Real.exp 1 * blochSemi (herglotz μ) := by
  have hF := (bloch_iff μ hc).2 hB
  have hm (k : ℕ) : blockSum μ k ≤ Paper.blockSup μ := le_csSup hB ⟨k,rfl⟩
  have h0 := (blockSum_nonneg μ 0).trans (hm 0)
  have hf : blochSemi (herglotz μ) ≤ 32*Paper.blockSup μ := by
    apply csSup_le
    · exact ⟨_,_,sample_mem 0,rfl⟩
    · rintro _ ⟨z,hz,rfl⟩
      have hr : ‖z‖ < 1 := by simpa [disc] using hz
      have h := weightedKernel_le (sub_pos.mpr hr) (blockSum_nonneg μ) hm
      linarith [bloch_weight_le_kernel μ hm hz]
  constructor
  · linarith
  · exact csSup_le (range_nonempty _) (fun _ ⟨k,hk⟩ => hk ▸ block_le_seminorm μ hc hF k)

theorem littleBloch_iff (μ : Measure Torus) [IsProbabilityMeasure μ] (hc : NonnegCoefficients μ) :
    LittleBloch (herglotz μ) ↔ Tendsto (blockSum μ) atTop (𝓝 0) := by
  constructor
  · intro hf
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨ρ,hρ,hweight⟩ := hf.2 (ε/5) (by positivity)
    obtain ⟨K,hK⟩ := eventually_atTop.mp (sample_tendsto.eventually_const_lt hρ)
    refine ⟨K, fun k hk => ?_⟩
    have hp : 0 < sampleRadius k := by linarith [(sample_bounds k).1]
    have hh := hweight (sampleRadius k : ℂ) (sample_mem k)
      (by simpa [abs_of_pos hp] using hK k hk)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (blockSum_nonneg μ k)]
    linarith [sample_lower μ hc k]
  · intro ht
    obtain ⟨B,hB⟩ := ht.bddAbove_range
    exact littleBloch_of_block_decay μ (fun k => hB ⟨k,rfl⟩) ht

end Holland.Counterexample.BlochConverse
