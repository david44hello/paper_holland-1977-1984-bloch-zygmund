-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Holland.Estimates.LayerCake
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-! # The log-weighted square sum in Corollary 5.2 -/

@[expose] public noncomputable section
namespace Holland.Estimates
open MeasureTheory Set Filter Holland.Paper
open scoped Topology Classical

private def L (t : ℝ) := 1 - Real.log t

private def kernel (p : ℝ) (t : ℝ) := Function.update (fun y : ℝ => L y ^ (-p)) 0 0 t

private def dk (p t : ℝ) := (p/t) * L t ^ (-p-1)

private theorem one_le_L {t : ℝ} (ht : t ∈ Ioc 0 1) : 1 ≤ L t := by
  unfold L
  linarith [Real.log_nonpos ht.1.le ht.2]

private theorem kernel_at {t : ℝ} (p : ℝ) (ht : t ≠ 0) : kernel p t = L t ^ (-p) :=
  Function.update_of_ne ht ..

private theorem kernel_deriv {p t : ℝ} (ht : t ∈ Ioc 0 1) :
    HasDerivAt (kernel p) (dk p t) t := by
  have hL : 0 < L t := lt_of_lt_of_le zero_lt_one (one_le_L ht)
  have hd := ((Real.hasDerivAt_log ht.1.ne').const_sub (1:ℝ)).rpow_const (p := -p) (Or.inl hL.ne')
  have he : kernel p =ᶠ[𝓝 t] (fun y => L y ^ (-p)) := by
    filter_upwards [eventually_ne_nhds ht.1.ne'] with y hy using kernel_at p hy
  apply HasDerivAt.congr_of_eventuallyEq _ he
  convert hd using 1 <;> first | rfl | (dsimp [L,dk]; ring)

private theorem kernel_cont {p : ℝ} (hp : 0 < p) : ContinuousOn (kernel p) (Icc 0 1) := by
  intro x hx
  by_cases h : x=0
  · subst x
    apply ContinuousAt.continuousWithinAt
    apply continuousAt_update_same.mpr
    have lim : Tendsto L (𝓝[≠] (0:ℝ)) atTop := by
      have hneg := tendsto_neg_atTop_iff.mpr Real.tendsto_log_nhdsNE_zero
      change Tendsto (fun y : ℝ => 1-Real.log y) _ _
      simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_left _ (1:ℝ) hneg
    exact (tendsto_rpow_neg_atTop hp).comp lim
  · exact (kernel_deriv (p := p) ⟨lt_of_le_of_ne hx.1 (Ne.symm h),hx.2⟩).continuousAt.continuousWithinAt

private def weight (ε t : ℝ) := t^2 * kernel (1+ε) t

private def dw (ε t : ℝ) := 2*t*kernel (1+ε) t + t^2*dk (1+ε) t

private theorem weight_deriv {ε t : ℝ} (ht : t ∈ Ioc 0 1) : HasDerivAt (weight ε) (dw ε t) t := by
  have hfun : weight ε = (id : ℝ → ℝ)^2 * kernel (1+ε) := by
    funext y
    simp [weight, Pi.mul_apply, Pi.pow_apply]
  rw [hfun]
  unfold dw
  simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one, id_eq, Pi.pow_apply, mul_one] using
    (((hasDerivAt_id t).pow 2).mul (kernel_deriv (p := 1+ε) ht))

private theorem dk_nonneg {p t : ℝ} (hp : 0 ≤ p) (ht : t ∈ Ioc 0 1) : 0 ≤ dk p t := by
  have hl := (one_le_L ht).trans' zero_le_one
  exact mul_nonneg (div_nonneg hp ht.1.le) (Real.rpow_nonneg hl _)

private theorem dw_nonneg {ε t : ℝ} (hε : 0 < ε) (ht : t ∈ Ioc 0 1) : 0 ≤ dw ε t := by
  have hl := (one_le_L ht).trans' zero_le_one
  have hd := dk_nonneg (show 0 ≤ 1+ε by linarith) ht
  rw [dw,kernel_at _ ht.1.ne']
  have := ht.1
  positivity

private theorem weight_eq_logWeighted {ε t : ℝ} (ht : t ∈ Icc 0 1) :
    weight ε t = logWeighted t ε := by
  by_cases hz : t=0
  · simp [weight,logWeighted,hz]
  · have hl := (one_le_L ⟨lt_of_le_of_ne ht.1 (Ne.symm hz),ht.2⟩).trans' zero_le_one
    rw [weight,kernel_at _ hz,Real.rpow_neg hl,logWeighted,if_neg hz,one_div,Real.log_inv]
    simp [L,sub_eq_add_neg,div_eq_mul_inv]

private theorem density_bound {ε t : ℝ} (hε : 0 < ε) (ht : t ∈ Ioc 0 1) :
    dw ε t / t^2 ≤ (3+ε)/ε * dk ε t := by
  have ht0 := ht.1.ne'
  have hl := one_le_L ht
  have hl0 : 0 < L t := by linarith
  let z := L t ^ (-(1+ε))
  have hz : 0 ≤ z := Real.rpow_nonneg hl0.le _
  have he : L t ^ (-(1+ε)-1) = z/(L t) := by
    rw [Real.rpow_sub hl0,Real.rpow_one]
  have ha : L t ^ (-ε-1) = z := by dsimp [z]; congr 1; ring
  have hsmall : z/L t ≤ z := div_le_self hz hl
  rw [dw,kernel_at _ ht0,dk,he,dk,ha]
  change (2*t*z + t^2*((1+ε)/t*(z/L t)))/t^2 ≤ _
  apply (div_le_iff₀ (sq_pos_of_pos ht.1)).mpr
  have hmul := mul_le_mul_of_nonneg_left hsmall (div_nonneg (show 0 ≤ 1+ε by linarith) ht.1.le)
  have hr : (3+ε)/ε*(ε/t*z)*t^2 = (3+ε)*t*z := by field_simp <;> ring
  rw [hr]
  have hfac : t^2*((1+ε)/t*z) = (1+ε)*t*z := by field_simp <;> ring
  nlinarith only [mul_le_mul_of_nonneg_left hmul (sq_nonneg t), hfac]

private theorem energy_from_count (x : ℕ → ℝ) (C ε : ℝ) (hC : 0 ≤ C) (hε : 0 < ε)
    (hx : ∀ i, x i ∈ Icc 0 1) (hc : ∀ s t, 0 < t → countAbove x s t ≤ C/t^2) :
    Summable (fun i => logWeighted (x i) ε) ∧
      ∑' i, logWeighted (x i) ε ≤ C*(3+ε)/ε := by
  have wc : ContinuousOn (weight ε) (Icc 0 1) :=
    (continuous_id.pow 2).continuousOn.mul (kernel_cont (by linarith))
  have wd (t : ℝ) (ht : t ∈ Ioo 0 1) := weight_deriv (ε := ε) ⟨ht.1,ht.2.le⟩
  have iW : IntervalIntegrable (dw ε) volume 0 1 := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
    exact intervalIntegral.integrableOn_deriv_of_nonneg wc wd (fun t ht => dw_nonneg hε ⟨ht.1,ht.2.le⟩)
  have iK : IntervalIntegrable (dk ε) volume 0 1 := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
    exact intervalIntegral.integrableOn_deriv_of_nonneg (kernel_cont hε)
      (fun t ht => kernel_deriv ⟨ht.1,ht.2.le⟩) (fun t ht => dk_nonneg hε.le ⟨ht.1,ht.2.le⟩)
  have primitive (a : ℝ) (ha : a ∈ Icc 0 1) : ∫ t in 0..a, dw ε t = logWeighted a ε := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ha.1
      (wc.mono (Icc_subset_Icc_right ha.2)) (fun t ht => wd t ⟨ht.1,ht.2.trans_le ha.2⟩)
      (iW.mono_set (by rw [uIcc_of_le ha.1,uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right ha.2))]
    rw [weight_eq_logWeighted ha, show weight ε 0 = 0 by simp [weight], sub_zero]
  have total : ∫ t in (0:ℝ)..1, dk ε t = 1 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one (kernel_cont hε)
      (fun t ht => kernel_deriv ⟨ht.1,ht.2.le⟩) iK]
    simp [kernel,L]
  let A := C*(3+ε)/ε
  have bound (s : Finset ℕ) : ∑ i ∈ s, logWeighted (x i) ε ≤ A := by
    calc
      _ = ∑ i ∈ s, (∫ t in 0..x i, dw ε t) := Finset.sum_congr rfl fun i _ => (primitive _ (hx i)).symm
      _ = ∫ t in 0..1, countAbove x s t * dw ε t := interval_layer x s 1 (dw ε) (fun i _ => hx i) iW
      _ ≤ ∫ t in 0..1, A * dk ε t := by
        apply intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
          (layer_integrable x s 1 (dw ε) iW) (iK.const_mul A)
        intro t ht
        have h₁ := mul_le_mul_of_nonneg_right (hc s t ht.1) (dw_nonneg hε ⟨ht.1,ht.2.le⟩)
        have h₂ := mul_le_mul_of_nonneg_left (density_bound hε ⟨ht.1,ht.2.le⟩) hC
        calc
          _ ≤ _ := h₁
          _ = C * (dw ε t / t^2) := by ring
          _ ≤ _ := h₂
          _ = A * dk ε t := by dsimp [A]; ring
      _ = A := by rw [intervalIntegral.integral_const_mul,total,mul_one]
  have hpos : 0 ≤ fun i => logWeighted (x i) ε := by
    intro i
    change 0 ≤ logWeighted (x i) ε
    rw [← weight_eq_logWeighted (hx i)]
    by_cases h : x i = 0
    · simp [weight,h]
    · have hl := (one_le_L ⟨lt_of_le_of_ne (hx i).1 (Ne.symm h),(hx i).2⟩).trans' zero_le_one
      rw [weight,kernel_at _ h]
      positivity
  exact ⟨summable_of_sum_le hpos bound,Real.tsum_le_of_sum_le hpos bound⟩

theorem global_log_of_local (hlocal : LocalWeak) (μ : Measure Torus) [IsProbabilityMeasure μ]
    (hb : BddAbove (Set.range (blockSum μ))) (ε : ℝ) (he : 0 < ε) :
    Summable (fun i => logWeighted (positiveCoeff μ i) ε) ∧
      ∑' i, logWeighted (positiveCoeff μ i) ε ≤ 56*(3+ε)/ε*blockSup μ := by
  let M := blockSup μ
  have hM (k : ℕ) : blockSum μ k ≤ M := le_csSup hb (Set.mem_range_self k)
  have hm : 0 ≤ M := (blockSum_nonneg μ 0).trans (hM 0)
  rcases hm.eq_or_lt with hz | hp
  · have zero (i : ℕ) : positiveCoeff μ i = 0 :=
      le_antisymm ((positiveCoeff_le_blockSup μ hb i).trans_eq hz.symm) (norm_nonneg _)
    change Summable _ ∧ _ ≤ 56*(3+ε)/ε*M
    simp [zero,hz.symm,logWeighted]
  · have hcol (k : ℕ) : collarSum μ k ≤ M := by
      unfold collarSum
      apply max_le
      · split_ifs <;> first | exact hm | exact hM _
      · exact max_le (hM _) (hM _)
    obtain ⟨hs,h⟩ := energy_from_count (positiveCoeff μ) (56*M) ε (by positivity) he
      (fun i => ⟨norm_nonneg _,norm_fsCoeff_le_one μ _⟩) (finite_count_of_local μ M hp hlocal hcol)
    exact ⟨hs,h.trans_eq (by dsimp [M]; ring)⟩

theorem globalSums_of_local (bound : LocalWeak) : GlobalSums := by
  intro μ hμ hb
  letI := hμ
  exact ⟨global_power_of_local bound μ hb,global_log_of_local bound μ hb⟩

end Holland.Estimates
