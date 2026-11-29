-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Holland.Counterexample.PoissonNecessity
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic

/-! # Curvature of a Poisson extension of continuous periodic boundary data -/

@[expose] public noncomputable section

namespace Holland.Supplement.PoissonConvolution

open Holland.Counterexample.PoissonNecessity MeasureTheory Set Filter Real
open scoped Topology

def mean (p U : ℝ → ℝ) (θ : ℝ) :=
  (2*π)⁻¹ * ∫ t in -π..π, p (θ-t)*U t

private theorem mean_deriv {p q U : ℝ → ℝ} (hp : Continuous p) (hq : Continuous q)
    (hU : Continuous U) (hd : ∀ u, HasDerivAt p (q u) u) (θ : ℝ) :
    HasDerivAt (mean p U) (mean q U θ) θ := by
  let f (y t : ℝ) := p (y-t)*U t
  let g (y t : ℝ) := q (y-t)*U t
  let S := Icc (θ-1) (θ+1)
  have hg : Continuous (Function.uncurry g) := (hq.comp (continuous_fst.sub continuous_snd)).mul (hU.comp continuous_snd)
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := θ-1) (b := θ+1)).prod (isCompact_uIcc (a := -π) (b := π))
    |>.bddAbove_image hg.norm.continuousOn
  have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := -π) (b := π) (F := f) (F' := g) (s := S) (bound := fun _ => B)
    (Icc_mem_nhds (by linarith : θ-1 < θ) (by linarith : θ < θ+1))
    (Eventually.of_forall fun y => ((hp.comp (continuous_const.sub continuous_id)).mul hU).aestronglyMeasurable)
    (((hp.comp (continuous_const.sub continuous_id)).mul hU).intervalIntegrable _ _)
    (((hq.comp (continuous_const.sub continuous_id)).mul hU).aestronglyMeasurable)
    (Eventually.of_forall fun t ht y hy => hB ⟨(y,t),⟨hy, uIoc_subset_uIcc ht⟩,rfl⟩)
    (intervalIntegrable_const)
    (Eventually.of_forall fun t _ y _ => by
      simpa only [f,g,Function.comp_apply,id_eq,one_mul,mul_one] using
        ((hd (y-t)).comp y ((hasDerivAt_id y).sub_const t)).mul_const (U t))
  exact h.2.const_mul _

theorem curvature {r : ℝ} (hr : r ∈ Ico 0 1) {U : ℝ → ℝ} (hU : Continuous U) :
    deriv (deriv (mean (kernel r) U)) = mean (second r) U := by
  have hp := fun t => kernel_hasDerivAt hr t
  have hq := fun t => first_hasDerivAt hr t
  have hpc := continuous_iff_continuousAt.mpr fun t => (hp t).continuousAt
  have hqc := continuous_iff_continuousAt.mpr fun t => (hq t).continuousAt
  rw [show deriv (mean (kernel r) U) = mean (first r) U from
    funext fun θ => (mean_deriv hpc hqc hU hp θ).deriv]
  exact funext fun θ => (mean_deriv hqc (continuous_second hr) hU hq θ).deriv

private theorem second_periodic (r : ℝ) : Function.Periodic (second r) (2*π) := by
  intro t
  simp only [second,den_eq,Real.sin_periodic t,Real.cos_periodic t]

theorem symmetric_curvature {r : ℝ} (hr : r ∈ Ico 0 1) {U : ℝ → ℝ}
    (hu : Continuous U) (hper : Function.Periodic U (2*π)) (θ : ℝ) :
    deriv (deriv (mean (kernel r) U)) θ =
      (4*π)⁻¹ * ∫ t in -π..π, second r t * Holland.secondDifference U θ t := by
  rw [curvature hr hu]
  let p := second r
  let g := fun t => p t * U (θ-t)
  have hgp : Function.Periodic g (2*π) := by
    intro t
    have he : θ-(t+2*π) = θ-t-2*π := by ring
    simp only [g,p,second_periodic r t,he,hper.sub_eq]
  have shift : (∫ t in -π..π, p (θ-t)*U t) = ∫ t in -π..π, g t := by
    have h := intervalIntegral.integral_comp_sub_left (a := -π) (b := π) g θ
    simp only [g,sub_sub_cancel] at h
    rw [h]
    convert hgp.intervalIntegral_add_eq (θ-π) (-π) using 2 <;> ring
  have rev : (∫ t in -π..π, p t * U (θ+t)) = ∫ t in -π..π, g t := by
    have h := intervalIntegral.integral_comp_neg (a := -π) (b := π) g
    simpa only [g,p,second_even,sub_neg_eq_add,neg_neg] using h
  have hp := continuous_second hr
  have i₁ : IntervalIntegrable (fun t => p t * U (θ+t)) volume (-π) π := (hp.mul (hu.comp ((continuous_const (y := θ)).add continuous_id))).intervalIntegrable (μ := volume) (-π) π
  have i₂ : IntervalIntegrable (fun t => p t * U (θ-t)) volume (-π) π := (hp.mul (hu.comp ((continuous_const (y := θ)).sub continuous_id))).intervalIntegrable (μ := volume) (-π) π
  have i₃ : IntervalIntegrable (fun t => p t * (2*U θ)) volume (-π) π := (hp.mul (continuous_const (y := 2*U θ))).intervalIntegrable (μ := volume) (-π) π
  have split (t : ℝ) : p t * Holland.secondDifference U θ t =
      (p t * U (θ+t) + p t * U (θ-t)) - p t * (2*U θ) := by unfold Holland.secondDifference; ring
  have hz : (∫ t in -π..π, p t) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => first_hasDerivAt hr t)
      ((continuous_second hr).intervalIntegrable _ _)]
    simp [first]
  change mean p U θ = (4*π)⁻¹ * ∫ t in -π..π, p t * Holland.secondDifference U θ t
  simp_rw [split]
  have i₁₂ : IntervalIntegrable (fun t => p t * U (θ+t) + p t * U (θ-t)) volume (-π) π := i₁.add i₂
  rw [intervalIntegral.integral_sub i₁₂ i₃, intervalIntegral.integral_add i₁ i₂,
    intervalIntegral.integral_mul_const,hz,zero_mul,sub_zero,rev,mean,shift]
  field_simp [Real.pi_ne_zero] <;> ring

theorem curvature_bound {r : ℝ} (hr : r ∈ Ico 0 1) {U : ℝ → ℝ}
    (hu : Continuous U) (hper : Function.Periodic U (2*π)) {A : ℝ} (hA : 0 ≤ A)
    (hZ : ∀ θ t : ℝ, 0 < t → |Holland.secondDifference U θ t| ≤ A*t) (θ : ℝ) :
    |deriv (deriv (mean (kernel r) U)) θ| ≤ (5*π/4)*A/(1-r) := by
  let b := fun t => |second r t * Holland.secondDifference U θ t|
  have hb : Continuous b := by
    unfold b Holland.secondDifference
    exact ((continuous_second hr).mul (((hu.comp ((continuous_const (y := θ)).add continuous_id)).add
      (hu.comp ((continuous_const (y := θ)).sub continuous_id))).sub continuous_const)).abs
  have be (t : ℝ) : b (-t) = b t := by simp only [b,second_even,Holland.secondDifference,← sub_eq_add_neg,sub_neg_eq_add]; ring_nf
  have hev : (∫ t in -π..π, b t) = 2*∫ t in 0..π, b t := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hb.intervalIntegrable (μ := volume) (-π) 0)
      (hb.intervalIntegrable (μ := volume) 0 π)]
    have h := intervalIntegral.integral_comp_neg (a := (0:ℝ)) (b := π) b
    simp only [be,neg_zero] at h
    rw [← h]; ring
  have hmono : (∫ t in 0..π, b t) ≤ A * ∫ t in 0..π, t*|second r t| := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on_of_le_Ioo Real.pi_pos.le (hb.intervalIntegrable ..)
      ((continuous_const.mul (continuous_id.mul (continuous_second hr).abs)).intervalIntegrable ..)
    intro t ht
    calc
      _ = |second r t| * |Holland.secondDifference U θ t| := abs_mul _ _
      _ ≤ |second r t| *(A*t) := mul_le_mul_of_nonneg_left (hZ θ t ht.1) (abs_nonneg _)
      _ = _ := by change _ = A*(t*|second r t|); ring
  rw [symmetric_curvature hr hu hper,abs_mul,abs_of_pos (by positivity : 0 < (4*π)⁻¹)]
  have hnorm := intervalIntegral.abs_integral_le_integral_abs (μ := volume) (f := fun t => second r t * Holland.secondDifference U θ t)
    (show -π ≤ π by linarith [Real.pi_pos])
  change _ ≤ ∫ t in -π..π, b t at hnorm
  rw [hev] at hnorm
  have hmain := mul_le_mul_of_nonneg_left (integral_weighted_abs_second_le hr) hA
  calc
    _ ≤ (4*π)⁻¹ * (2*(A*(5*π^2/(2*(1-r))))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith only [hnorm,hmono,hmain]
    _ = _ := by field_simp [Real.pi_ne_zero,(sub_pos.mpr hr.2).ne'] <;> ring

/-- The far part of the Poisson curvature decays uniformly as r tends to one.
The quadratic lower bound avoids dividing by sin(η/2). -/
theorem far_second {r η t : ℝ} (hr : r ∈ Ico (1/2:ℝ) 1)
    (hη : 0 < η) (ht : t ∈ Icc η π) :
    |second r t| ≤ (5*π^4/η^4)*(1-r) := by
  have h0 : 0 ≤ r := by linarith [hr.1]
  have hd := den_quadratic_lower h0 (show t ∈ Icc 0 π from ⟨hη.le.trans ht.1,ht.2⟩)
  have hηπ : 0 < 2*η^2/π^2 := by positivity
  have hden : 2*η^2/π^2 ≤ den r t := by
    refine le_trans ?_ hd
    have ht2 := pow_le_pow_left₀ hη.le ht.1 2
    have hp := mul_le_mul_of_nonneg_right hr.1 (sq_nonneg t)
    field_simp [Real.pi_pos]
    nlinarith [sq_nonneg (π*(1-r))]
  have hnum : 20*r*(1-r) ≤ 20*(1-r) := by nlinarith [sq_nonneg (1-r)]
  calc
    _ ≤ 20*r*(1-r)/(den r t)^2 := abs_second_le ⟨h0,hr.2⟩ t
    _ ≤ 20*(1-r)/(2*η^2/π^2)^2 :=
      div_le_div₀ (by positivity [sub_nonneg.mpr hr.2.le]) hnum (sq_pos_of_pos hηπ)
        (pow_le_pow_left₀ hηπ.le hden 2)
    _ = _ := by field_simp [Real.pi_ne_zero,hη.ne']; ring

end Holland.Supplement.PoissonConvolution
