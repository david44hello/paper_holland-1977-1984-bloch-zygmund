-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Holland.Counterexample.HardyTwo
public import Mathlib.Analysis.Complex.Hadamard
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.Tactic

/-! # The Fourier pairing at the endpoints of the Hausdorff–Young interpolation -/

@[expose] public noncomputable section
namespace Holland.Estimates.Interpolation
open MeasureTheory Complex
open scoped Classical

instance haarProbability : IsProbabilityMeasure haar := by
  unfold haar
  infer_instance

def meanCLM : C(Torus,ℂ) →L[ℂ] ℂ :=
  (L1.integralCLM' ℂ).comp (ContinuousMap.toLp 1 haar ℂ)

theorem meanCLM_apply (f : C(Torus,ℂ)) : meanCLM f = ∫ x, f x ∂haar := by
  let g := ContinuousMap.toLp 1 haar ℂ f
  change L1.integralCLM' ℂ g = _
  rw [← L1.integral_eq', L1.integral_eq_integral]
  apply integral_congr_ae
  exact ContinuousMap.coeFn_toLp haar f

def pairing (s : Finset ℤ) (f : C(Torus,ℂ)) (v : ℤ → ℂ) : ℂ :=
  ∑ k ∈ s, fourierCoeff (T := (1:ℝ)) f k * v k

theorem coeff_via_mean (f : C(Torus,ℂ)) (k : ℤ) :
    fourierCoeff (T := (1:ℝ)) f k = meanCLM ((fourier (-k))*f) := by rw [meanCLM_apply]; rfl

theorem coeff_L1 (f : C(Torus,ℂ)) (k : ℤ) :
    ‖fourierCoeff (T := (1:ℝ)) f k‖ ≤ ∫ x, ‖f x‖ ∂haar := by
  rw [coeff_via_mean,meanCLM_apply]
  calc
    _ ≤ _ := norm_integral_le_integral_norm _
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with x
      change ‖fourier (-k) x * f x‖ = _
      rw [norm_mul,show ‖fourier (-k) x‖ = 1 from Circle.norm_coe _,one_mul]

theorem pairing_L1 (s : Finset ℤ) (f : C(Torus,ℂ)) (v : ℤ → ℂ) :
    ‖pairing s f v‖ ≤ (∫ x, ‖f x‖ ∂haar) * ∑ k ∈ s, ‖v k‖ := by
  calc
    _ ≤ _ := norm_sum_le _ _
    _ ≤ ∑ k ∈ s, (∫ x, ‖f x‖ ∂haar) * ‖v k‖ := by
      apply Finset.sum_le_sum
      intro k _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (coeff_L1 f k) (norm_nonneg _)
    _ = _ := (Finset.mul_sum ..).symm

theorem pairing_L2 (s : Finset ℤ) (f : C(Torus,ℂ)) (v : ℤ → ℂ) :
    ‖pairing s f v‖ ≤ Real.sqrt (∫ x, ‖f x‖^2 ∂haar) * Real.sqrt (∑ k ∈ s, ‖v k‖^2) := by
  have hp := Holland.Counterexample.parseval_continuous f.continuous
  have hle := (hp.summable.sum_le_tsum s (fun _ _ => sq_nonneg _)).trans_eq hp.tsum_eq
  calc
    _ ≤ ∑ k ∈ s, ‖fourierCoeff (T := (1:ℝ)) f k * v k‖ := norm_sum_le _ _
    _ = ∑ k ∈ s, ‖fourierCoeff (T := (1:ℝ)) f k‖ * ‖v k‖ := by simp only [norm_mul]
    _ ≤ _ := Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hle) (Real.sqrt_nonneg _)

/-- An entire family with prescribed positive amplitude and fixed continuous phase. -/
def family (phase : C(Torus,ℂ)) (logAmp : C(Torus,ℂ)) (p : ℝ) (z : ℂ) : C(Torus,ℂ) :=
  phase * NormedSpace.exp (((p:ℂ)*(1-z/2)) • logAmp)

theorem family_diff (phase logAmp : C(Torus,ℂ)) (p : ℝ) :
    Differentiable ℂ (family phase logAmp p) := by
  unfold family
  apply Differentiable.const_mul
  exact (differentiable_exp_smul_const ℂ logAmp).comp (by fun_prop)

theorem family_eval (phase logAmp : C(Torus,ℂ)) (p : ℝ) (z : ℂ) (x : Torus) :
    family phase logAmp p z x = phase x * Complex.exp (((p:ℂ)*(1-z/2))*logAmp x) := by
  have he := NormedSpace.map_exp (ContinuousMap.evalAlgHom ℂ ℂ x)
    (ContinuousMap.evalCLM ℂ x).continuous (((p:ℂ)*(1-z/2)) • logAmp)
  change phase x * _ = phase x * _
  rw [Complex.exp_eq_exp_ℂ]
  exact congrArg (phase x * ·) he

theorem pairing_diff (s : Finset ℤ) {F : ℂ → C(Torus,ℂ)} (hF : Differentiable ℂ F)
    {v : ℂ → ℤ → ℂ} (hv : ∀ k ∈ s, Differentiable ℂ (fun z => v z k)) :
    Differentiable ℂ (fun z => pairing s (F z) (v z)) := by
  unfold pairing
  apply Differentiable.fun_sum
  intro k hk
  simp_rw [coeff_via_mean]
  exact ((meanCLM.differentiable.comp (hF.const_mul _))).mul (hv k hk)

end Holland.Estimates.Interpolation
