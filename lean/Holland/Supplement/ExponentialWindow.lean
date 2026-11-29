-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Holland.Counterexample.SignedPrimitive
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! # Fourier coefficients of the truncated exponential and its periodic autocorrelation -/

@[expose] public noncomputable section

namespace Holland.Supplement.ExponentialWindow

open MeasureTheory Set Filter Holland.Counterexample.SignedDyadic
open scoped Real ComplexConjugate

abbrev m : Measure Torus := AddCircle.haarAddCircle

/-- The argument d is the length on the period-one circle. -/
def mask (d : ℝ) (x : Torus) := if rep x ≤ d then Real.exp (-(rep x)/d) else 0

def autocorr (d : ℝ) (x : Torus) : ℂ :=
  ∫ t, ((mask d t * mask d (t-x) : ℝ) : ℂ) ∂m

private theorem measurable_mask (d : ℝ) : Measurable (mask d) := by
  have hr : Measurable rep :=
    measurable_subtype_coe.comp (AddCircle.measurableEquivIco 1 0).measurable
  exact Measurable.ite (measurableSet_le hr measurable_const)
    (Real.measurable_exp.comp (hr.neg.div_const d)) measurable_const

private theorem mask_bound {d : ℝ} (hd : 0 < d) (x : Torus) : |mask d x| ≤ 1 := by
  unfold mask
  split
  · rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (rep_bounds x).1) hd.le
  · norm_num

theorem coeff_autocorr {d : ℝ} (hd : 0 < d) (n : ℤ) :
    fourierCoeff (autocorr d) n = (‖fourierCoeff (fun x => (mask d x : ℂ)) n‖ ^ 2 : ℝ) := by
  let f (x t : Torus) : ℂ := fourier (-n) x * ((mask d t * mask d (t-x) : ℝ) : ℂ)
  have hInt : Integrable (Function.uncurry f) (m.prod m) := by
    refine Integrable.of_bound ?_ 1 ?_
    · exact (((fourier (-n)).continuous.measurable.comp measurable_fst).mul
        (Complex.continuous_ofReal.measurable.comp (((measurable_mask d).comp measurable_snd).mul
          ((measurable_mask d).comp (measurable_snd.sub measurable_fst))))).aestronglyMeasurable
    · apply Eventually.of_forall
      rintro ⟨x,t⟩
      change ‖fourier (-n) x * ((mask d t * mask d (t-x) : ℝ) : ℂ)‖ ≤ 1
      simp only [norm_mul, fourier_apply,Circle.norm_coe,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul]
      exact mul_le_one₀ (mask_bound hd _) (abs_nonneg _) (mask_bound hd _)
  let a := fourierCoeff (fun x => (mask d x : ℂ)) n
  have inner (t : Torus) : (∫ x, f x t ∂m) = (fourier (-n) t * mask d t) * conj a := by
    rw [← integral_sub_left_eq_self (fun x => f x t) m t]
    have he (y : Torus) : f (t-y) t =
        (fourier (-n) t * mask d t) * conj (fourier (-n) y * (mask d y : ℂ)) := by
      unfold f
      rw [sub_sub_cancel]
      simp only [sub_eq_add_neg,char_add,char_neg_arg,neg_neg,map_mul,
        ← fourier_neg,Complex.conj_ofReal,Complex.ofReal_mul]
      ring
    simp_rw [he]
    rw [integral_const_mul,integral_conj]
    rfl
  change (∫ x, fourier (-n) x * (∫ t, ((mask d t * mask d (t-x) : ℝ) : ℂ) ∂m) ∂m) = _
  simp_rw [← integral_const_mul]
  change (∫ x, ∫ t, f x t ∂m ∂m) = _
  rw [integral_integral_swap hInt]
  simp_rw [inner]
  rw [integral_mul_const]
  change a * conj a = _
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]

def factor (d : ℝ) (n : ℤ) : ℂ := 1 + ((2*π*(n:ℝ)*d : ℝ) : ℂ)*Complex.I

theorem mask_fourier {d : ℝ} (hd : 0 < d) (hd1 : d < 1) (n : ℤ) :
    fourierCoeff (fun x => (mask d x : ℂ)) n =
      (d:ℂ)*(1-Complex.exp (-(factor d n)))/factor d n := by
  let q : ℂ := -factor d n / (d:ℂ)
  have hf : factor d n ≠ 0 := by
    intro h
    have hr := congrArg Complex.re h
    simpa [factor,Complex.mul_re] using hr
  have hq : q ≠ 0 := div_ne_zero (neg_ne_zero.mpr hf) (Complex.ofReal_ne_zero.mpr hd.ne')
  let g (x : ℝ) := Complex.exp (q*x)
  have he (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
      fourier (-n) (x : Torus) • (mask d (x:Torus) : ℂ) = (Ioc 0 d).indicator g x := by
    have hrep : rep (x : Torus) = x := (rep_coe _).trans (Int.fract_eq_self.mpr ⟨hx.1.le,hx.2⟩)
    by_cases hxd : x ≤ d
    · rw [indicator_of_mem (show x ∈ Ioc 0 d from ⟨hx.1,hxd⟩),mask,hrep,ite_eq_left hxd,smul_eq_mul,
        fourier_coe_apply, Complex.ofReal_exp, ← Complex.exp_add]
      unfold g q factor
      congr 1
      push_cast
      field_simp [hd.ne'] <;> ring
    · rw [indicator_of_notMem (fun h : x ∈ Ioc 0 d => hxd h.2), mask,hrep,ite_eq_right hxd]
      simp
  have hcut : Ioc 0 d ⊆ Ioo (0:ℝ) 1 := fun _ hx => ⟨hx.1,hx.2.trans_lt hd1⟩
  rw [fourierCoeff_eq_intervalIntegral _ n 0]
  simp only [zero_add,div_one,one_smul,intervalIntegral.integral_of_le zero_le_one,
    ← setIntegral_congr_set (Ioo_ae_eq_Ioc : Ioo (0:ℝ) 1 =ᵐ[volume] Ioc 0 1)]
  rw [setIntegral_congr_fun measurableSet_Ioo he, integral_indicator measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.mpr hcut,
    ← intervalIntegral.integral_of_le hd.le]
  change (∫ x in (0:ℝ)..d, Complex.exp (q*x)) = _
  rw [integral_exp_mul_complex hq]
  have hqd : q * (d:ℂ) = -factor d n := div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hd.ne')
  rw [hqd]
  simp only [Complex.ofReal_zero,mul_zero,Complex.exp_zero]
  dsimp only [q]
  field_simp [hf,hd.ne'] <;> ring

/-- The printed coefficient in radians, including the zero mode. -/
theorem printed_coefficient {δ : ℝ} (hδ : 0 < δ) (hπ : δ < π) (n : ℤ) :
    fourierCoeff (autocorr (δ/(2*π))) n =
      ((δ^2 * ‖1-Complex.exp (-1 - (((n:ℝ)*δ:ℝ):ℂ)*Complex.I)‖^2 /
          (4*π^2*(1+((n:ℝ)*δ)^2)) : ℝ) : ℂ) := by
  let d := δ/(2*π)
  have hd : 0 < d := div_pos hδ (by positivity)
  have hd1 : d < 1 := (div_lt_one (by positivity)).2 (by linarith [Real.pi_pos])
  have he : factor d n = 1 + (((n:ℝ)*δ:ℝ):ℂ)*Complex.I := by
    unfold factor d
    congr 2
    push_cast
    field_simp [Real.pi_ne_zero] <;> ring
  have hnorm : ‖factor d n‖^2 = 1+((n:ℝ)*δ)^2 := by
    rw [he,Complex.sq_norm,Complex.normSq_apply]
    simp [Complex.mul_re,Complex.mul_im,sq]
  rw [coeff_autocorr hd,mask_fourier hd hd1,norm_div,norm_mul,div_pow,mul_pow,
    hnorm,he,neg_add,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd]
  apply congrArg Complex.ofReal
  dsimp only [d]
  field_simp [Real.pi_ne_zero,show 1+((n:ℝ)*δ)^2 ≠ 0 by positivity] <;> ring

/-- Strict positivity, also at rational arc lengths and at zero frequency. -/
theorem positive_decay {δ : ℝ} (hδ : 0 < δ) (hπ : δ < π) (n : ℤ) :
    let b := (fourierCoeff (autocorr (δ/(2*π))) n).re
    0 < b ∧ b ≤ ((δ^2+1)/π^2)/(1+(n:ℝ)^2) := by
  let z := Complex.exp (-1 - (((n:ℝ)*δ:ℝ):ℂ)*Complex.I)
  have hz : ‖z‖ = Real.exp (-1) := by
    rw [show ‖z‖ = Real.exp (-1 - (((n:ℝ)*δ:ℝ):ℂ)*Complex.I).re from Complex.norm_exp _]
    simp [Complex.mul_re]
  have hlt : ‖z‖ < 1 := hz.trans_lt (Real.exp_lt_one_iff.mpr (by norm_num))
  have hnz : 1-z ≠ 0 := sub_ne_zero.mpr fun he => hlt.ne (by rw [← he,norm_one])
  have hnorm : ‖1-z‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
  have hden : 0 < 1+((n:ℝ)*δ)^2 := by positivity
  dsimp only
  rw [printed_coefficient hδ hπ n,Complex.ofReal_re]
  change 0 < δ^2*‖1-z‖^2/(4*π^2*(1+((n:ℝ)*δ)^2)) ∧ _
  constructor
  · exact div_pos (mul_pos (sq_pos_of_pos hδ) (sq_pos_of_pos (norm_pos_iff.mpr hnz))) (by positivity)
  · change δ^2*‖1-z‖^2/(4*π^2*(1+((n:ℝ)*δ)^2)) ≤ _
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hnorm 2) (sq_nonneg δ)) (by positivity)).trans ?_
    rw [div_div]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have hn := sq_nonneg (n:ℝ)
    have hd := sq_nonneg (δ^2*(n:ℝ))
    nlinarith [mul_nonneg (sq_nonneg π) hd, sq_nonneg π]

end Holland.Supplement.ExponentialWindow
