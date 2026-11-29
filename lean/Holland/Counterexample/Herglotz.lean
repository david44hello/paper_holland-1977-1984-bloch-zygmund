-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Holland.Defs.Basic
import Mathlib.Analysis.Complex.Poisson
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-! # The Herglotz transform of a circle probability -/

@[expose] public noncomputable section

namespace Holland.Counterexample

open MeasureTheory Filter
open scoped Topology ComplexConjugate

private theorem norm_character (t : Torus) (n : ℤ) : ‖fourier n t‖ = 1 := Circle.norm_coe _

private theorem disc_norm {z : ℂ} (hz : z ∈ disc) : ‖z‖ < 1 := by
  simpa [disc, Metric.mem_ball, dist_zero_right] using hz

private theorem kernel_continuous {z : ℂ} (hz : z ∈ disc) :
    Continuous (fun t : Torus => (fourier 1 t + z) / (fourier 1 t - z)) := by
  exact ((fourier 1).continuous.add continuous_const).div
    ((fourier 1).continuous.sub continuous_const) (fun t => sub_ne_zero.mpr fun h =>
      (disc_norm hz).ne (by rw [← h, norm_character]))

theorem herglotz_re_pos (μ : Measure Torus) [IsProbabilityMeasure μ] {z : ℂ} (hz : z ∈ disc) :
    0 < (herglotz μ z).re := by
  let w := fun t : Torus => (fourier 1 t + z)/(fourier 1 t-z)
  have hi : Integrable w μ := (kernel_continuous hz).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have lo (t : Torus) : (1-‖z‖)/(1+‖z‖) ≤ (w t).re := by
    simpa only [sub_zero, w] using
      (le_re_herglotzRieszKernel (c := 0) (w := z) (R := 1)
        (z := fourier 1 t) (by simpa [Metric.mem_sphere] using norm_character t 1) hz)
  have hh := integral_mono (μ := μ) (integrable_const ((1-‖z‖)/(1+‖z‖))) hi.re lo
  have hl : 0 < (1-‖z‖)/(1+‖z‖) := div_pos (sub_pos.mpr (disc_norm hz)) (by positivity)
  change 0 < RCLike.re (∫ t, w t ∂μ)
  rw [← integral_re hi]
  exact hl.trans_le (by simpa using hh)

private theorem fourier_neg_nat (t : Torus) (n : ℕ) :
    fourier (-(n:ℤ)) t = (fourier (-1) t)^n := by
  induction n with
  | zero => simp [fourier_zero]
  | succ n ih =>
    rw [Nat.cast_succ, neg_add, fourier_add, ih, pow_succ]

private theorem hasSum_kernel {z : ℂ} (hz : z ∈ disc) (t : Torus) :
    HasSum (fun n : ℕ => (if n = 0 then 1 else 2 * fourier (-(n:ℤ)) t) * z^n)
      ((fourier 1 t + z)/(fourier 1 t-z)) := by
  let a := fourier (-1) t * z
  have hn : ‖a‖ < 1 := by simpa [a, norm_mul, norm_character] using disc_norm hz
  have hs := ((hasSum_geometric_of_norm_lt_one hn).mul_left 2).sub
    (hasSum_ite_eq (0:ℕ) (1:ℂ))
  have hunit : fourier 1 t * fourier (-1) t = 1 := by
    rw [← fourier_add]
    norm_num [fourier_zero]
  have hw : fourier 1 t - z ≠ 0 := sub_ne_zero.mpr (fun h =>
    (disc_norm hz).ne (by rw [← h, norm_character]))
  have hden : 1-a ≠ 0 := sub_ne_zero.mpr (fun h => hn.ne (by rw [← h, norm_one]))
  convert hs using 1
  · funext n
    by_cases h : n = 0
    · subst n; norm_num
    · simp only [h, if_false, sub_zero, a, mul_pow, fourier_neg_nat, mul_assoc]
  · field_simp [hw,hden]
    dsimp only [a]
    linear_combination (-2*z) * hunit

theorem herglotz_taylor (μ : Measure Torus) [IsProbabilityMeasure μ] :
    HasTaylorCoefficients (herglotz μ) (fun n => if n=0 then 1 else 2*fsCoeff μ n) := by
  intro z hz
  let term := fun (n : ℕ) (t : Torus) =>
    (if n=0 then (1:ℂ) else 2 * fourier (-(n:ℤ)) t) * z^n
  have meas (n : ℕ) : AEStronglyMeasurable (term n) μ := by
    by_cases h : n=0
    · simp only [term, h, if_true, pow_zero, mul_one]
      exact aestronglyMeasurable_const
    · dsimp only [term]
      simp only [h, if_false]
      apply Continuous.aestronglyMeasurable
      fun_prop
  have hb (n : ℕ) : ∀ᵐ t ∂μ, ‖term n t‖ ≤ 2*‖z‖^n := by
    filter_upwards with t
    by_cases h : n = 0
    · subst n; norm_num [term]
    · simp [term,h,norm_mul,norm_pow,norm_character]
  have hs := hasSum_integral_of_dominated_convergence (μ := μ)
    (fun (n:ℕ) (_:Torus) => 2*‖z‖^n) meas hb
    (ae_of_all _ fun _ => (summable_geometric_of_lt_one (norm_nonneg z) (disc_norm hz)).mul_left 2)
    (integrable_const _) (ae_of_all _ (hasSum_kernel hz))
  unfold herglotz
  convert hs using 1
  funext n
  by_cases h : n = 0
  · simp [term,h]
  · simp only [term,h,if_false,fsCoeff, integral_mul_const, integral_const_mul]

end Holland.Counterexample
