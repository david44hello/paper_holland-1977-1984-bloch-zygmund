-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- The normalized exponential window and its Fourier coefficients.
module

public import Holland.Supplement.ExponentialSupport
import all Holland.Counterexample.Localization
import Mathlib.Tactic

/-! # The original singular probability localized by the exponential window -/

@[expose] public noncomputable section

namespace Holland.Supplement.ExponentialWindow

open Holland.Counterexample MeasureTheory Set Filter
open scoped Topology Real ENNReal

def coeff (d : ℝ) (n : ℤ) := (fourierCoeff (autocorr d) n).re
def decayConstant (d : ℝ) := ((2*π*d)^2+1)/π^2

theorem coeff_bounds {d : ℝ} (hd : 0 < d) (hd' : d < 1/2) (n : ℤ) :
    0 < coeff d n ∧ coeff d n ≤ decayConstant d / (1+(n:ℝ)^2) := by
  have hπ : 2*π*d < π := by linarith [mul_lt_mul_of_pos_left hd' (show (0:ℝ) < 2*π by positivity)]
  have h := positive_decay (δ := 2*π*d) (by positivity) hπ n
  rw [show 2*π*d/(2*π) = d by field_simp] at h
  exact h

theorem coeff_pos {d : ℝ} (hd : 0 < d) (hd' : d < 1/2) (n : ℤ) :
    0 < coeff d n := (coeff_bounds hd hd' n).1

theorem summable_coeff {d : ℝ} (hd : 0 < d) (hd' : d < 1/2) : Summable (coeff d) := by
  let C := decayConstant d
  have hc : 0 ≤ C := by dsimp [C,decayConstant]; positivity
  have h := (hasSum_ite_eq (0:ℤ) (coeff d 0)).summable.add
    ((Real.summable_one_div_int_pow.mpr (by decide : 1 < 2)).mul_left C)
  apply Summable.of_nonneg_of_le (fun j => (coeff_pos hd hd' j).le) _ h
  intro n
  by_cases hn : n=0
  · simp [hn]
  · simp only [hn,ite_false,zero_add]
    refine (coeff_bounds hd hd' n).2.trans ?_
    rw [← mul_div_assoc,mul_one]
    exact div_le_div_of_nonneg_left hc (sq_pos_of_ne_zero (by exact_mod_cast hn)) (by linarith)

def continuousWindow (d : ℝ) (hd : 0 < d) : C(Torus,ℂ) :=
  ⟨autocorr d,by
    rw [show autocorr d = fun t => ((window d t:ℝ):ℂ) from funext (autocorr_eq d)]
    exact Complex.continuous_ofReal.comp (window_continuous hd)⟩

/-- Summation in the uniform norm of continuous functions on the circle. -/
theorem uniform_window {d : ℝ} (hd : 0 < d) (hd' : d < 1/2) :
    HasSum (fun n : ℤ ↦ (coeff d n : ℂ) • (fourier n : C(Torus,ℂ))) (continuousWindow d hd) := by
  have hc (n : ℤ) : fourierCoeff (continuousWindow d hd) n = ((coeff d n:ℝ):ℂ) := by
    change fourierCoeff (autocorr d) n = _
    simp only [coeff,coeff_autocorr hd n,Complex.ofReal_re]
  have hs : Summable (fourierCoeff (continuousWindow d hd)) := by
    rw [funext hc]
    exact Complex.summable_ofReal.mpr (summable_coeff hd hd')
  simpa only [hc] using hasSum_fourier_series_of_summable hs

theorem hasSum_window {d : ℝ} (hd : 0 < d) (hd' : d < 1/2) (x : Torus) :
    HasSum (fun n : ℤ => (coeff d n : ℂ)*fourier n x) ((window d x : ℝ):ℂ) := by
  rw [← autocorr_eq]
  exact (ContinuousMap.evalCLM ℂ x).hasSum (uniform_window hd hd')

def weighted (d : ℝ) : Measure Torus :=
  (Construction.μ : Measure Torus).withDensity (fun x ↦ ENNReal.ofReal (window d x))

def normalizer (d : ℝ) : ℝ := ∫ x, window d x ∂(Construction.μ : Measure Torus)

def localized (d : ℝ) : Measure Torus := ENNReal.ofReal (normalizer d)⁻¹ • weighted d

theorem weighted_univ {d : ℝ} (hd : 0 < d) : weighted d univ = ENNReal.ofReal (normalizer d) := by
  have hi := (window_continuous hd).integrable_of_hasCompactSupport
    (μ := (Construction.μ : Measure Torus)) (HasCompactSupport.of_compactSpace _)
  rw [weighted, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, normalizer,
    ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (window_nonneg d))]

theorem normalizer_pos {d : ℝ} (hd : 0 < d) (hd' : d < 1/2) : 0 < normalizer d := by
  have hi := (window_continuous hd).integrable_of_hasCompactSupport
    (μ := (Construction.μ : Measure Torus)) (HasCompactSupport.of_compactSpace _)
  apply (integral_pos_iff_support_of_nonneg (window_nonneg d) hi).mpr
  have h0 : (0 : Torus) ∈ (Construction.μ : Measure Torus).support := by
    rw [Construction.support_measure]; trivial
  apply (Measure.mem_support_iff_forall _).mp h0
  have hn : window d 0 ≠ 0 := ((window_pos_iff hd hd' 0).2 (by simpa using hd)).ne'
  exact ((window_continuous hd).isOpen_support).mem_nhds hn

theorem localized_probability {d : ℝ} (hd : 0 < d) (hd' : d < 1/2) : IsProbabilityMeasure (localized d) := by
  constructor
  rw [localized, Measure.smul_apply, smul_eq_mul, weighted_univ hd,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr (normalizer_pos hd hd').le), inv_mul_cancel₀ (normalizer_pos hd hd').ne',
    ENNReal.ofReal_one]

/-- The Fourier coefficient of the windowed measure is an absolutely
convergent convolution with the coefficients of the original witness. -/
theorem hasSum_fsCoeff_weighted {d : ℝ} (hd : 0 < d) (hd' : d < 1/2) (n : ℤ) :
    HasSum (fun k : ℤ ↦ (coeff d k : ℂ) * fsCoeff Construction.μ (n-k)) (fsCoeff (weighted d) n) := by
  let m := (Construction.μ : Measure Torus)
  let f (k : ℤ) (x : Torus) := (coeff d k : ℂ) * fourier (-(n-k)) x
  have hi (k : ℤ) : Integrable (f k) m :=
    ((fourier (-(n-k))).continuous.const_mul _).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hnorm (k : ℤ) (x : Torus) : ‖f k x‖ = coeff d k := by
    change ‖(coeff d k : ℂ) * fourier (-(n-k)) x‖ = _
    rw [norm_mul, (show ‖fourier (-(n-k)) x‖ = 1 from Circle.norm_coe _),
      mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (coeff_pos hd hd' k)]
  have hs : Summable (fun k : ℤ ↦ ∫ x, ‖f k x‖ ∂m) := by
    simpa only [hnorm, integral_const, probReal_univ, one_smul] using summable_coeff hd hd'
  have hpt (x : Torus) : HasSum (fun k ↦ f k x) (fourier (-n) x * (window d x : ℂ)) := by
    apply ((hasSum_window hd hd' x).mul_left (fourier (-n) x)).congr_fun
    intro k
    change (coeff d k : ℂ) * fourier (-(n-k)) x = _
    rw [show -(n-k) = -n+k by omega, fourier_add]
    ac_rfl
  have hval : (∫ x, ∑' k, f k x ∂m) = fsCoeff (weighted d) n := by
    have hw : Measurable (fun x : Torus ↦ ENNReal.ofReal (window d x)) :=
      ENNReal.measurable_ofReal.comp (window_continuous hd).measurable
    rw [fsCoeff, weighted, integral_withDensity_eq_integral_toReal_smul hw
      (ae_of_all m fun _ ↦ ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    exact ae_of_all m fun x ↦ by
      change (∑' k, f k x) = (ENNReal.ofReal (window d x)).toReal • fourier (-n) x
      rw [(hpt x).tsum_eq, ENNReal.toReal_ofReal (window_nonneg d x), Complex.real_smul, mul_comm]
  rw [← hval]
  apply (hasSum_integral_of_summable_integral_norm hi hs).congr_fun
  intro k
  exact (integral_const_mul (coeff d k : ℂ) (fun x : Torus ↦ fourier (-(n-k)) x)).symm

theorem weighted_coeff_lower {d : ℝ} (hd : 0 < d) (hd' : d < 1/2) (n k : ℤ) :
    coeff d k * (fsCoeff Construction.μ (n-k)).re ≤ (fsCoeff (weighted d) n).re := by
  have hs : HasSum (fun l : ℤ ↦ coeff d l * (fsCoeff Construction.μ (n-l)).re)
      (fsCoeff (weighted d) n).re := by
    simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] using
      Complex.hasSum_re (hasSum_fsCoeff_weighted hd hd' n)
  exact (hs.summable.le_tsum k (fun l _ ↦ mul_nonneg (coeff_pos hd hd' l).le
    (Construction.nonnegative_coefficients (n-l)).2)).trans_eq hs.tsum_eq

theorem fsCoeff_localized (d : ℝ) (n : ℤ) :
    fsCoeff (localized d) n = (ENNReal.ofReal (normalizer d)⁻¹).toReal • fsCoeff (weighted d) n :=
  integral_smul_measure _ _

theorem localized_coeff_pos {d : ℝ} (hd : 0 < d) (hd' : d < 1/2) (n : ℤ) :
    0 < (fsCoeff (localized d) n).re := by
  have hl := weighted_coeff_lower hd hd' n n
  rw [sub_self, fsCoeff_zero, Complex.one_re, mul_one] at hl
  rw [fsCoeff_localized, ENNReal.toReal_ofReal (inv_pos.mpr (normalizer_pos hd hd')).le,
    Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact mul_pos (inv_pos.mpr (normalizer_pos hd hd')) ((coeff_pos hd hd' n).trans_le hl)

/-- The two individual convolution terms used in the printed lower bound. -/
theorem localized_coeff_lower_max {d : ℝ} (hd : 0 < d) (hd' : d < 1/2) (n : ℤ) :
    (normalizer d)⁻¹ * max (coeff d n) (coeff d 0 * (fsCoeff Construction.μ n).re)
      ≤ (fsCoeff (localized d) n).re := by
  have h₁ := weighted_coeff_lower hd hd' n n
  have h₂ := weighted_coeff_lower hd hd' n 0
  rw [sub_self,fsCoeff_zero,Complex.one_re,mul_one] at h₁
  rw [sub_zero] at h₂
  rw [fsCoeff_localized, ENNReal.toReal_ofReal (inv_pos.mpr (normalizer_pos hd hd')).le,
    Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  exact mul_le_mul_of_nonneg_left (max_le h₁ h₂) (inv_pos.mpr (normalizer_pos hd hd')).le

theorem hasSum_normalizer {d : ℝ} (hd : 0 < d) (hd' : d < 1/2) :
    HasSum (fun l : ℤ ↦ coeff d l * (fsCoeff Construction.μ (-l)).re) (normalizer d) := by
  have h := Complex.hasSum_re (hasSum_fsCoeff_weighted hd hd' 0)
  have h₀ : (fsCoeff (weighted d) 0).re = normalizer d := by
    simp [fsCoeff,Measure.real,weighted_univ hd,ENNReal.toReal_ofReal (normalizer_pos hd hd').le]
  simpa only [zero_sub,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,h₀] using h

theorem normalizer_ge_coeff_zero {d : ℝ} (hd : 0 < d) (hd' : d < 1/2) :
    coeff d 0 ≤ normalizer d := by
  have hs := hasSum_normalizer hd hd'
  have h := hs.summable.le_tsum 0 (fun n _ ↦ mul_nonneg (coeff_pos hd hd' n).le
    (Construction.nonnegative_coefficients (-n)).2)
  simpa only [neg_zero,fsCoeff_zero,Complex.one_re,mul_one,hs.tsum_eq] using h

theorem hasSum_localized_re {d : ℝ} (hd : 0 < d) (hd' : d < 1/2) (n : ℤ) :
    HasSum (fun l : ℤ ↦ (normalizer d)⁻¹ * (coeff d l * (fsCoeff Construction.μ (n-l)).re))
      (fsCoeff (localized d) n).re := by
  rw [fsCoeff_localized, ENNReal.toReal_ofReal (inv_pos.mpr (normalizer_pos hd hd')).le,
    Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  simpa only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using
    (Complex.hasSum_re (hasSum_fsCoeff_weighted hd hd' n)).mul_left (normalizer d)⁻¹

theorem localized_ac (d : ℝ) : localized d ≪ (Construction.μ : Measure Torus) :=
  Measure.smul_absolutelyContinuous.trans (withDensity_absolutelyContinuous _ _)

theorem localized_singular (d : ℝ) : (localized d).MutuallySingular haar :=
  Construction.singular_measure.mono_ac (localized_ac d) Measure.AbsolutelyContinuous.rfl

theorem localized_atomless (d : ℝ) : NullSingletonClass (localized d) := by
  letI := Construction.nullSingleton_measure
  exact ⟨fun x ↦ localized_ac d (measure_singleton x)⟩

theorem localized_even {d : ℝ} (hd : 0 < d) : EvenMeasure (localized d) := by
  let m := (Construction.μ : Measure Torus)
  have hm : MeasurePreserving (fun x : Torus ↦ -x) m m := ⟨measurable_neg, Construction.even_measure⟩
  have h : EvenMeasure (weighted d) := by
    apply Measure.ext
    intro s hs
    rw [Measure.map_apply measurable_neg hs, weighted, withDensity_apply _ (measurable_neg hs),
      withDensity_apply _ hs]
    have hw : Measurable (fun x : Torus ↦ ENNReal.ofReal (window d x)) :=
      ENNReal.measurable_ofReal.comp (window_continuous hd).measurable
    simpa only [window_neg] using hm.setLIntegral_comp_preimage hs hw
  unfold EvenMeasure localized
  rw [Measure.map_smul _ measurable_neg.aemeasurable, h]

theorem localized_nonnegCoefficients {d : ℝ} (hd : 0 < d) (hd' : d < 1/2) :
    NonnegCoefficients (localized d) := by
  intro n
  refine ⟨?_, (localized_coeff_pos hd hd' n).le⟩
  have hs := Complex.hasSum_im (hasSum_fsCoeff_weighted hd hd' n)
  have hz (k : ℤ) : ((coeff d k : ℂ) * fsCoeff Construction.μ (n-k)).im = 0 := by
    simp only [Complex.mul_im, Complex.ofReal_im, (Construction.nonnegative_coefficients _).1,
      mul_zero, zero_mul, add_zero]
  have him : (fsCoeff (weighted d) n).im = 0 := by simpa only [hz, tsum_zero] using hs.tsum_eq.symm
  rw [fsCoeff_localized, Complex.real_smul, Complex.mul_im, Complex.ofReal_im, him, mul_zero, zero_mul, add_zero]

theorem not_summable_localized_sq {d : ℝ} (hd : 0 < d) (hd' : d < 1/2) :
    ¬ Summable (fun j ↦ Paper.positiveCoeff (localized d) j ^ 2) := by
  intro hs
  let c := (normalizer d)⁻¹ * coeff d 0
  have hc : 0 < c := mul_pos (inv_pos.mpr (normalizer_pos hd hd')) (coeff_pos hd hd' 0)
  have hnorm (k : ℤ) : ‖fsCoeff Construction.μ k‖ = (fsCoeff Construction.μ k).re := by
    have he : fsCoeff Construction.μ k = ((fsCoeff Construction.μ k).re : ℂ) := by
      apply Complex.ext
      · rfl
      · exact (Construction.nonnegative_coefficients k).1
    conv_lhs => rw [he]
    exact Complex.norm_of_nonneg (Construction.nonnegative_coefficients k).2
  have hle (n : ℤ) : c * ‖fsCoeff Construction.μ n‖ ≤ ‖fsCoeff (localized d) n‖ := by
    have h := weighted_coeff_lower hd hd' n 0
    rw [sub_zero] at h
    refine le_trans ?_ (Complex.re_le_norm _)
    rw [fsCoeff_localized, ENNReal.toReal_ofReal (inv_pos.mpr (normalizer_pos hd hd')).le, Complex.real_smul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hnorm]
    exact (mul_assoc _ _ _).le.trans (mul_le_mul_of_nonneg_left h (inv_pos.mpr (normalizer_pos hd hd')).le)
  apply Construction.not_summable_positiveCoeff_sq
  apply Summable.of_nonneg_of_le (fun j ↦ sq_nonneg _) _ (hs.mul_left (c^2)⁻¹)
  intro j
  rw [inv_mul_eq_div, le_div_iff₀ (sq_pos_of_pos hc), mul_comm, ← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg hc.le (norm_nonneg _)) (hle _) 2


theorem localized_support {d : ℝ} (hd : 0 < d) (hd' : d < 1/2) :
    (localized d).support = Localization.arc d := by
  let μ := (Construction.μ : Measure Torus)
  have zero_weight (h : Torus → ℝ) (hc : Continuous h) (hn : ∀ t, 0 ≤ h t)
      {z : ℝ} (hz : 0 < z) (S : Set Torus) :
      (ENNReal.ofReal z • μ.withDensity (fun t => ENNReal.ofReal (h t))) S = 0 ↔
        μ (Function.support h ∩ S) = 0 := by
    rw [Measure.smul_apply,smul_eq_mul,mul_eq_zero,or_iff_right (ENNReal.ofReal_pos.mpr hz).ne']
    have hm : Measurable (fun t ↦ ENNReal.ofReal (h t)) := ENNReal.measurable_ofReal.comp hc.measurable
    rw [withDensity_apply_eq_zero hm]
    have he : {t | ENNReal.ofReal (h t) ≠ 0} = Function.support h := by
      ext t
      change ENNReal.ofReal (h t) ≠ 0 ↔ h t ≠ 0
      rw [ne_eq,ENNReal.ofReal_eq_zero,not_le]
      exact (hn t).lt_iff_ne'
    rw [he]
  have hnull (S : Set Torus) : localized d S = 0 ↔ Localization.localized d S = 0 := by
    change (ENNReal.ofReal (normalizer d)⁻¹ • μ.withDensity _) S = 0 ↔
      (ENNReal.ofReal (Localization.normalizer d)⁻¹ • μ.withDensity _) S = 0
    rw [zero_weight (window d) (window_continuous hd) (window_nonneg d) (inv_pos.mpr (normalizer_pos hd hd')) S,
      zero_weight (Localization.window d) (Localization.window_continuous d) (Localization.window_nonneg d)
        (inv_pos.mpr (Localization.normalizer_pos hd)) S, support_window_eq_tent hd hd']
  rw [← Localization.localized_support hd hd']
  ext x
  simp only [Measure.mem_support_iff_forall,pos_iff_ne_zero,ne_eq,hnull]

end Holland.Supplement.ExponentialWindow
