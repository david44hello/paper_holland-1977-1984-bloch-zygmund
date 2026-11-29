-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Holland.Supplement.PoissonConvolution
public import Holland.Supplement.SchwarzStep
public import Holland.Counterexample.SignedPrimitive
public import Holland.Estimates.TaylorTrace
import all Holland.Counterexample.Herglotz
import Mathlib.Tactic

/-! # The analytic potential of the centered signed primitive -/

@[expose] public noncomputable section

namespace Holland.Supplement.PrimitivePotential

open MeasureTheory Set Filter Complex Holland.Counterexample Holland.Counterexample.SignedDyadic
open scoped Topology Real

abbrev m : Measure Torus := AddCircle.haarAddCircle

def U (s : Signed) (x : Torus) := W s x - ∫ y, W s y ∂m
def H (s : Signed) (z : ℂ) :=
  I * ∫ t : Torus, ((fourier 1 t+z)/(fourier 1 t-z)) * (U s t : ℂ) ∂m
def coeffH (s : Signed) (n : ℕ) : ℂ := coeff s n / ((π:ℂ)*n)
def euler (f : ℂ → ℂ) (z : ℂ) := z * deriv f z
def Φ (s : Signed) := euler (euler (H s))

private theorem center_coeff (s : Signed) (hs : Atomless s) {n : ℤ} (hn : n ≠ 0) :
    fourierCoeff (fun x => (U s x : ℂ)) n = coeff s n / (2*π*I*n) := by
  have hi : Integrable (fun x : Torus => fourier (-n) x * ((W s x : ℝ):ℂ)) m := ((fourier (-n)).continuous.mul (continuous_ofReal.comp (continuous_W s hs))).integrable_of_hasCompactSupport
    (.of_compactSpace _) (μ := m)
  have hj : Integrable (fun x : Torus => fourier (-n) x * ((∫ y, W s y ∂m : ℝ):ℂ)) m :=
    ((fourier (-n)).continuous.mul continuous_const).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hz : (∫ x, fourier (-n) x * ((∫ y, W s y ∂m : ℝ):ℂ) ∂m) = 0 := by
    change fourierCoeff (fun _ : Torus => ((∫ y, W s y ∂m : ℝ):ℂ)) n = 0
    rw [fourierCoeff_const,Pi.single_eq_of_ne hn]
  change (∫ x, fourier (-n) x * ((U s x : ℝ):ℂ) ∂m) = _
  simp only [U, Complex.ofReal_sub,mul_sub,integral_sub hi hj,hz,sub_zero]
  exact fourierCoeff_W s hs hn

theorem H_series (s : Signed) (hs : Atomless s) : HasTaylorCoefficients (H s) (coeffH s) := by
  intro z hz
  let u := U s
  have hu : Continuous u := (continuous_W s hs).sub continuous_const
  let term (n : ℕ) (t : Torus) := (if n=0 then (1:ℂ) else 2*fourier (-(n:ℤ)) t)*z^n*(u t:ℂ)
  obtain ⟨B,hB⟩ := isCompact_univ.bddAbove_image hu.norm.continuousOn
  have hB' (x : Torus) : ‖u x‖ ≤ B := hB ⟨x,mem_univ _,rfl⟩
  have hmeas (n : ℕ) : AEStronglyMeasurable (term n) m := by
    by_cases hn : n = 0 <;> simp only [term,hn,ite_true,ite_false] <;> apply Continuous.aestronglyMeasurable <;> fun_prop
  have hdom (n : ℕ) : ∀ᵐ t ∂m, ‖term n t‖ ≤ (2*B)*‖z‖^n := by
    apply Eventually.of_forall
    intro t
    have h₁ : ‖(if n=0 then (1:ℂ) else 2*fourier (-(n:ℤ)) t)‖ ≤ 2 := by
      split <;> simp [norm_mul,fourier_apply,Circle.norm_coe]
    simp only [term,norm_mul,norm_pow,Complex.norm_real]
    calc
      _ ≤ (2*‖z‖^n)*B := mul_le_mul (mul_le_mul_of_nonneg_right h₁ (by positivity)) (hB' t) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hlim := hasSum_integral_of_dominated_convergence (μ := m)
    (fun (n : ℕ) (_ : Torus) => (2*B)*‖z‖^n) hmeas hdom
    (Eventually.of_forall fun _ => (summable_geometric_of_lt_one (norm_nonneg z) (disc_norm hz)).mul_left _)
    (integrable_const _) (Eventually.of_forall fun t => (hasSum_kernel hz t).mul_right (u t : ℂ))
  apply (hlim.mul_left I).congr_fun
  intro n
  by_cases hn : n=0
  · subst n
    simp only [term,ite_true,pow_zero,one_mul,mul_one,coeffH,Nat.cast_zero,mul_zero,div_zero]
    have hμ : (∫ x, u x ∂m) = 0 := by
      rw [show u = fun x => W s x - ∫ y, W s y ∂m from rfl,
        integral_sub ((continuous_W s hs).integrable_of_hasCompactSupport (.of_compactSpace _)) (integrable_const _)]
      simp
    rw [integral_complex_ofReal,hμ,Complex.ofReal_zero,mul_zero]
  · have hc := center_coeff s hs (n := (n:ℤ)) (by exact_mod_cast hn)
    have he (t : Torus) : term n t = (2*z^n)*(fourier (-(n:ℤ)) t*(u t:ℂ)) := by simp only [term,ite_eq_right hn]; ring
    simp_rw [he]
    rw [integral_const_mul]
    change coeffH s n*z^n = I*((2*z^n)*fourierCoeff (fun t => (U s t:ℂ)) n)
    rw [hc,coeffH]
    push_cast
    field_simp [Complex.I_ne_zero,show (π:ℂ) ≠ 0 by exact_mod_cast Real.pi_ne_zero,
      show (n:ℂ) ≠ 0 by exact_mod_cast hn] <;> ring

theorem euler_series {F : ℂ → ℂ} {a : ℕ → ℂ} (ha : HasTaylorCoefficients F a) :
    HasTaylorCoefficients (euler F) (fun n => (n:ℂ)*a n) := by
  intro z hz
  have h := ((Holland.Estimates.taylor_derivative_coeffs ha) z hz).mul_left z
  apply (hasSum_nat_add_iff' 1).mp
  simp only [Finset.sum_range_one,Nat.cast_zero,zero_mul,mul_zero,sub_zero]
  apply h.congr_fun
  intro n
  push_cast
  rw [pow_succ]
  ring

theorem Φ_series (s : Signed) (hs : Atomless s) :
    HasTaylorCoefficients (Φ s) (fun n => (n:ℂ)*coeff s n/π) := by
  intro z hz
  apply (euler_series (euler_series (H_series s hs)) z hz).congr_fun
  intro n
  by_cases hn : n = 0
  · simp [hn]
  · simp only [coeffH]
    field_simp [show (π:ℂ) ≠ 0 by exact_mod_cast Real.pi_ne_zero,
      show (n:ℂ) ≠ 0 by exact_mod_cast hn] <;> ring

def wave (t : ℝ) := Complex.exp ((t:ℂ)*I)
private theorem wave_char (t : ℝ) : fourier 1 (phase t) = wave t := by
  rw [phase,fourier_coe_apply,wave]
  congr 1
  push_cast
  field_simp [Real.pi_ne_zero] <;> ring

private theorem real_kernel {r : ℝ} (hr : r ∈ Ico 0 1) (θ t : ℝ) :
    (((wave t + (r:ℂ)*wave θ)/(wave t - (r:ℂ)*wave θ))).re =
      PoissonNecessity.kernel r (θ-t) := by
  have hn (a : ℝ) : ‖wave a‖ = 1 := Complex.norm_exp_ofReal_mul_I a
  have hD : ‖wave t - (r:ℂ)*wave θ‖^2 = PoissonNecessity.den r (θ-t) := by
    rw [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,
      norm_mul,hn,hn,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr.1,PoissonNecessity.den_eq]
    simp only [wave,map_mul,Complex.conj_ofReal,Complex.mul_re,Complex.mul_im,Complex.conj_re,
      Complex.conj_im,Complex.ofReal_re,Complex.ofReal_im,Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im,Real.cos_sub]
    ring
  have hk := congrFun (poissonKernel_eq_re_herglotzRieszKernel (c := 0) (w := (r:ℂ)*wave θ)) (wave t)
  simp only [poissonKernel_def,herglotzRieszKernel_def,Function.comp_apply,sub_zero,norm_mul,hn,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr.1,mul_one,one_pow,hD] at hk
  exact hk.symm

private theorem angular_integral (v : Torus → ℝ) :
    (∫ t, v t ∂m) = (2*π)⁻¹ * ∫ a in -π..π, v (phase a) := by
  have h := AddCircle.intervalIntegral_preimage 1 (-(1/2):ℝ) v
  have hvol : (volume : Measure Torus) = m := by simp [AddCircle.volume_eq_smul_haarAddCircle]
  have hsub := intervalIntegral.integral_comp_mul_left (fun a => v (phase a)) (by positivity : (2*π:ℝ) ≠ 0)
    (a := -(1/2:ℝ)) (b := (1/2:ℝ))
  rw [hvol,show -(1/2:ℝ)+1=1/2 by norm_num] at h
  rw [show 2*π*(-(1/2 : ℝ)) = -π by ring,show 2*π*(1/2:ℝ) = π by ring,smul_eq_mul] at hsub
  rw [← h]
  convert hsub using 1
  · apply intervalIntegral.integral_congr
    intro t _
    simp [phase,Real.pi_ne_zero]

theorem imag_H (s : Signed) (hs : Atomless s) {r : ℝ} (hr : r ∈ Ico 0 1) (θ : ℝ) :
    (H s ((r:ℂ)*wave θ)).im = PoissonConvolution.mean (PoissonNecessity.kernel r) (fun a => U s (phase a)) θ := by
  let z := (r:ℂ)*wave θ
  have hz : z ∈ disc := by simpa [z,wave,disc,norm_mul,Real.norm_eq_abs,abs_of_nonneg hr.1] using hr.2
  have hi : Integrable (fun t : Torus => ((fourier 1 t+z)/(fourier 1 t-z))*(U s t:ℂ)) m := ((kernel_continuous hz).mul (continuous_ofReal.comp ((continuous_W s hs).sub continuous_const))).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _) (μ := m)
  rw [H,Complex.I_mul_im]
  change RCLike.re (∫ t : Torus, ((fourier 1 t+z)/(fourier 1 t-z))*(U s t:ℂ) ∂m) = _
  rw [← integral_re hi,angular_integral]
  apply congrArg (fun b : ℝ => (2*π)⁻¹ * b)
  apply intervalIntegral.integral_congr
  intro t _
  change ((((fourier 1 (phase t) + z)/(fourier 1 (phase t)-z))*(U s (phase t):ℂ))).re = _
  simp only [z,wave_char,Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,mul_zero,sub_zero,real_kernel hr]

end Holland.Supplement.PrimitivePotential
