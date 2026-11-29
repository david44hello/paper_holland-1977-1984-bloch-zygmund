-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Holland.Counterexample.FullSupport
public import Holland.Counterexample.WitnessEnergy
public import Holland.Counterexample.Zygmund
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Tactic

/-! # A compactly supported window with strictly positive Fourier coefficients

The radius `d` is measured on the period-one circle. The squared tent
has support on the prescribed arc, and its cosine coefficients are
strictly positive even when the radius is rational.
-/

@[expose] public noncomputable section

namespace Holland.Counterexample.Localization

open MeasureTheory Filter Set Real
open scoped Topology ENNReal ComplexConjugate

def window (d : ℝ) (x : Torus) : ℝ := (max (d - ‖x‖) 0) ^ 2

theorem window_nonneg (d : ℝ) (x : Torus) : 0 ≤ window d x := sq_nonneg _

theorem window_continuous (d : ℝ) : Continuous (window d) :=
  ((continuous_const.sub continuous_norm).max continuous_const).pow 2

theorem window_neg (d : ℝ) (x : Torus) : window d (-x) = window d x := by simp [window]

def windowMap (d : ℝ) : C(Torus, ℂ) :=
  ⟨fun x ↦ (window d x : ℂ), Complex.continuous_ofReal.comp (window_continuous d)⟩

private theorem fourier_re (n : ℤ) (x : ℝ) :
    (fourier n (x : Torus)).re = Real.cos (2 * π * (n : ℝ) * x) := by
  rw [fourier_coe_apply, ← Complex.exp_ofReal_mul_I_re]
  congr 2
  push_cast
  ring

private theorem coe_norm {x : ℝ} (hx : |x| ≤ 1 / 2) : ‖(x : Torus)‖ = |x| :=
  (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr (by simpa using hx)

def angularFrequency (n : ℤ) : ℝ := 2 * π * (n : ℝ)

private theorem coeff_cosine {d : ℝ} (hd : 0 < d) (hd' : d < 1/2) (n : ℤ) :
    fourierCoeff (windowMap d) n = ((∫ x in 0..d, 2 * (d-x)^2 * Real.cos (angularFrequency n * x) : ℝ) : ℂ) := by
  let f (x : ℝ) : ℂ := fourier (-n) (x : Torus) * (window d (x : Torus) : ℂ)
  have hf : Continuous f := ((fourier (-n)).continuous.mul (windowMap d).continuous).comp
    (AddCircle.continuous_mk' 1)
  have symm (x : ℝ) : f (-x) + f x = ((2 * window d (x : Torus) * Real.cos (angularFrequency n * x) : ℝ) : ℂ) := by
    have hc : fourier (-n) (-(x : Torus)) = conj (fourier (-n) (x : Torus)) := by
      rw [← fourier_neg]
      simp only [fourier_apply, smul_neg, neg_smul]
    have hr : (fourier (-n) (x : Torus)).re = Real.cos (angularFrequency n * x) := by
      rw [fourier_re, Int.cast_neg, show 2 * π * -(n : ℝ) * x = -(angularFrequency n * x) by unfold angularFrequency; ring,
        Real.cos_neg]
    simp only [f, AddCircle.coe_neg, window_neg, hc, ← add_mul]
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.add_re, Complex.conj_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero, hr]
      ring
    · simp only [Complex.mul_im, Complex.add_im, Complex.conj_im, Complex.ofReal_im,
        mul_zero, neg_add_cancel, zero_mul, add_zero]
  have hfull : fourierCoeff (windowMap d) n = ∫ x in -(1/2 : ℝ)..1/2, f x := by
    rw [fourierCoeff_eq_intervalIntegral _ _ (-(1/2 : ℝ))]
    norm_num [f, windowMap, smul_eq_mul]
  have hhalf : (∫ x in -(1/2 : ℝ)..1/2, f x) = ∫ x in (0:ℝ)..1/2, f (-x) + f x := by
    have hi : IntervalIntegrable (fun x ↦ f (-x)) volume 0 (1/2) :=
      (hf.comp continuous_neg).intervalIntegrable _ _
    rw [intervalIntegral.integral_add hi (hf.intervalIntegrable 0 (1/2)),
      intervalIntegral.integral_comp_neg f, neg_zero, intervalIntegral.integral_add_adjacent_intervals
        (hf.intervalIntegrable (-(1/2)) 0) (hf.intervalIntegrable 0 (1/2))]
  let g (x : ℝ) := 2 * window d (x : Torus) * Real.cos (angularFrequency n * x)
  have hg : Continuous g := (continuous_const.mul ((window_continuous d).comp
    (AddCircle.continuous_mk' 1))).mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have hpos (x : ℝ) (hx : x ∈ Icc 0 (1/2 : ℝ)) : window d (x : Torus) = (max (d-x) 0)^2 := by
    rw [window, coe_norm (x := x) (by simpa only [abs_of_nonneg hx.1] using hx.2), abs_of_nonneg hx.1]
  have hz : (∫ x in d..1/2, g x) = 0 := by
    calc
      _ = ∫ _ in d..1/2, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le hd'.le] at hx
        simp only [g, hpos x ⟨hd.le.trans hx.1, hx.2⟩, max_eq_right (sub_nonpos.mpr hx.1)]
        ring
      _ = _ := by simp
  rw [hfull, hhalf]
  simp_rw [symm]
  rw [intervalIntegral.integral_ofReal]
  apply congrArg Complex.ofReal
  change (∫ x in 0..1/2, g x) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable (a := 0) (b := d))
    (hg.intervalIntegrable (a := d) (b := 1/2)), hz, add_zero]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le hd.le] at hx
  simp only [g, hpos x ⟨hx.1, hx.2.trans hd'.le⟩, max_eq_left (sub_nonneg.mpr hx.2)]

private theorem cosine_integral {w : ℝ} (hw : w ≠ 0) (d : ℝ) :
    (∫ x in 0..d, 2 * (d-x)^2 * Real.cos (w*x)) =
      4 * (d - Real.sin (w*d)/w) / w^2 := by
  let A (x : ℝ) := 2 * (d-x)^2 * Real.sin (w*x) / w -
    4 * (d-x) * Real.cos (w*x) / w^2 - 4 * Real.sin (w*x) / w^3
  have hder (x : ℝ) : HasDerivAt A (2 * (d-x)^2 * Real.cos (w*x)) x := by
    have hs := (Real.hasDerivAt_sin (w*x)).comp x ((hasDerivAt_id x).const_mul w)
    have hc := (Real.hasDerivAt_cos (w*x)).comp x ((hasDerivAt_id x).const_mul w)
    have hd := (hasDerivAt_const x d).sub (hasDerivAt_id x)
    convert (((((hd.pow 2).const_mul 2).mul hs).div_const w).sub
      (((hd.const_mul 4).mul hc).div_const (w^2))).sub ((hs.const_mul 4).div_const (w^3)) using 1
    all_goals try funext y
    all_goals dsimp [A, Function.comp_def, id] <;> field_simp [hw] <;> ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := A) (fun x _ ↦ hder x)
    ((show Continuous (fun x : ℝ ↦ 2 * (d-x)^2 * Real.cos (w*x)) by fun_prop).intervalIntegrable 0 d)]
  simp [A]
  <;> field_simp [hw] <;> ring

def coeff (d : ℝ) (n : ℤ) : ℝ :=
  if n = 0 then 2 * d^3 / 3 else 4 * (d - Real.sin (angularFrequency n * d) / angularFrequency n) / (angularFrequency n)^2

theorem fourierCoeff_window {d : ℝ} (hd : 0 < d) (hd' : d < 1/2) (n : ℤ) :
    fourierCoeff (windowMap d) n = (coeff d n : ℂ) := by
  rw [coeff_cosine hd hd']
  apply congrArg Complex.ofReal
  by_cases hn : n = 0
  · subst n
    simp only [angularFrequency, Int.cast_zero, mul_zero, zero_mul, Real.cos_zero, mul_one, coeff, ite_true]
    let A (x : ℝ) := -(2/3 : ℝ) * (d-x)^3
    have hder (x : ℝ) : HasDerivAt A (2 * (d-x)^2) x := by
      convert (((hasDerivAt_const x d).sub (hasDerivAt_id x)).pow 3).const_mul (-(2/3 : ℝ)) using 1
        <;> dsimp [A, id] <;> ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := A) (fun x _ ↦ hder x)
      ((show Continuous (fun x : ℝ ↦ 2 * (d-x)^2) by fun_prop).intervalIntegrable 0 d)]
    dsimp [A]
    ring
  · rw [coeff, ite_eq_right hn, cosine_integral (by
      unfold angularFrequency
      exact mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) (Int.cast_ne_zero.mpr hn))]

theorem coeff_pos {d : ℝ} (hd : 0 < d) (n : ℤ) : 0 < coeff d n := by
  by_cases hn : n = 0
  · simp [coeff, hn]; positivity
  have hw : angularFrequency n ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) (Int.cast_ne_zero.mpr hn)
  have h := Real.abs_sin_lt_abs (mul_ne_zero hw hd.ne')
  rw [abs_mul, abs_of_pos hd] at h
  have hlt : |Real.sin (angularFrequency n*d) / angularFrequency n| < d := by
    rw [abs_div, div_lt_iff₀ (abs_pos.mpr hw)]
    simpa only [mul_comm] using h
  rw [coeff, ite_eq_right hn]
  exact div_pos (mul_pos (by norm_num) (sub_pos.mpr ((le_abs_self _).trans_lt hlt))) (sq_pos_of_ne_zero hw)

theorem coeff_le_inv_sq {d : ℝ} (hd : 0 < d) {n : ℤ} (hn : n ≠ 0) :
    coeff d n ≤ (8*d / (2*π)^2) * (1 / (n : ℝ)^2) := by
  have hw : angularFrequency n ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) (Int.cast_ne_zero.mpr hn)
  have h := Real.abs_sin_lt_abs (mul_ne_zero hw hd.ne')
  rw [abs_mul, abs_of_pos hd] at h
  have hb : |Real.sin (angularFrequency n*d) / angularFrequency n| < d := by
    rw [abs_div, div_lt_iff₀ (abs_pos.mpr hw)]
    simpa only [mul_comm] using h
  rw [coeff, ite_eq_right hn]
  calc
    _ ≤ (8*d) / (angularFrequency n)^2 := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      linarith [(abs_lt.mp hb).1]
    _ = _ := by unfold angularFrequency; rw [mul_pow]; ring

theorem summable_coeff {d : ℝ} (hd : 0 < d) : Summable (coeff d) := by
  let C := 8*d / (2*π)^2
  have h : Summable (fun n : ℤ ↦ (if n = 0 then coeff d 0 else 0) + C * (1/(n : ℝ)^2)) :=
    (hasSum_ite_eq (0 : ℤ) (coeff d 0)).summable.add
      ((Real.summable_one_div_int_pow.mpr (by decide : 1 < 2)).mul_left C)
  apply Summable.of_nonneg_of_le (fun n ↦ (coeff_pos hd n).le) _ h
  intro n
  by_cases hn : n = 0
  · simp [hn]
  · simpa [hn, C] using coeff_le_inv_sq hd hn

theorem hasSum_window {d : ℝ} (hd : 0 < d) (hd' : d < 1/2) (x : Torus) :
    HasSum (fun k : ℤ ↦ (coeff d k : ℂ) * fourier k x) ((window d x : ℝ) : ℂ) := by
  have hs : Summable (fourierCoeff (windowMap d)) := by
    rw [show fourierCoeff (windowMap d) = (fun k : ℤ ↦ (coeff d k : ℂ)) from
      funext (fourierCoeff_window hd hd')]
    exact Complex.summable_ofReal.mpr (summable_coeff hd)
  change HasSum _ ((windowMap d) x)
  simpa only [fourierCoeff_window hd hd', smul_eq_mul] using
    has_pointwise_sum_fourier_series_of_summable hs x

def weighted (d : ℝ) : Measure Torus :=
  (Construction.μ : Measure Torus).withDensity (fun x ↦ ENNReal.ofReal (window d x))

def normalizer (d : ℝ) : ℝ := ∫ x, window d x ∂(Construction.μ : Measure Torus)

def localized (d : ℝ) : Measure Torus := ENNReal.ofReal (normalizer d)⁻¹ • weighted d

theorem weighted_univ (d : ℝ) : weighted d univ = ENNReal.ofReal (normalizer d) := by
  have hi := (window_continuous d).integrable_of_hasCompactSupport
    (μ := (Construction.μ : Measure Torus)) (HasCompactSupport.of_compactSpace _)
  rw [weighted, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, normalizer,
    ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (window_nonneg d))]

theorem normalizer_pos {d : ℝ} (hd : 0 < d) : 0 < normalizer d := by
  have hi := (window_continuous d).integrable_of_hasCompactSupport
    (μ := (Construction.μ : Measure Torus)) (HasCompactSupport.of_compactSpace _)
  apply (integral_pos_iff_support_of_nonneg (window_nonneg d) hi).mpr
  have h0 : (0 : Torus) ∈ (Construction.μ : Measure Torus).support := by
    rw [Construction.support_measure]; trivial
  apply (Measure.mem_support_iff_forall _).mp h0
  have hn : window d 0 ≠ 0 := by simp [window, max_eq_left hd.le, hd.ne']
  exact ((window_continuous d).isOpen_support).mem_nhds hn

theorem localized_probability {d : ℝ} (hd : 0 < d) : IsProbabilityMeasure (localized d) := by
  constructor
  rw [localized, Measure.smul_apply, smul_eq_mul, weighted_univ,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr (normalizer_pos hd).le), inv_mul_cancel₀ (normalizer_pos hd).ne',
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
      mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (coeff_pos hd k)]
  have hs : Summable (fun k : ℤ ↦ ∫ x, ‖f k x‖ ∂m) := by
    simpa only [hnorm, integral_const, probReal_univ, one_smul] using summable_coeff hd
  have hpt (x : Torus) : HasSum (fun k ↦ f k x) (fourier (-n) x * (window d x : ℂ)) := by
    apply ((hasSum_window hd hd' x).mul_left (fourier (-n) x)).congr_fun
    intro k
    change (coeff d k : ℂ) * fourier (-(n-k)) x = _
    rw [show -(n-k) = -n+k by omega, fourier_add]
    ac_rfl
  have hval : (∫ x, ∑' k, f k x ∂m) = fsCoeff (weighted d) n := by
    have hw : Measurable (fun x : Torus ↦ ENNReal.ofReal (window d x)) :=
      ENNReal.measurable_ofReal.comp (window_continuous d).measurable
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
  exact (hs.summable.le_tsum k (fun l _ ↦ mul_nonneg (coeff_pos hd l).le
    (Construction.nonnegative_coefficients (n-l)).2)).trans_eq hs.tsum_eq

theorem fsCoeff_localized (d : ℝ) (n : ℤ) :
    fsCoeff (localized d) n = (ENNReal.ofReal (normalizer d)⁻¹).toReal • fsCoeff (weighted d) n :=
  integral_smul_measure _ _

theorem localized_coeff_pos {d : ℝ} (hd : 0 < d) (hd' : d < 1/2) (n : ℤ) :
    0 < (fsCoeff (localized d) n).re := by
  have hl := weighted_coeff_lower hd hd' n n
  rw [sub_self, fsCoeff_zero, Complex.one_re, mul_one] at hl
  rw [fsCoeff_localized, ENNReal.toReal_ofReal (inv_pos.mpr (normalizer_pos hd)).le,
    Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact mul_pos (inv_pos.mpr (normalizer_pos hd)) ((coeff_pos hd n).trans_le hl)

theorem localized_ac (d : ℝ) : localized d ≪ (Construction.μ : Measure Torus) :=
  Measure.smul_absolutelyContinuous.trans (withDensity_absolutelyContinuous _ _)

theorem localized_singular (d : ℝ) : (localized d).MutuallySingular haar :=
  Construction.singular_measure.mono_ac (localized_ac d) Measure.AbsolutelyContinuous.rfl

theorem localized_atomless (d : ℝ) : NullSingletonClass (localized d) := by
  letI := Construction.nullSingleton_measure
  exact ⟨fun x ↦ localized_ac d (measure_singleton x)⟩

theorem localized_even (d : ℝ) : EvenMeasure (localized d) := by
  let m := (Construction.μ : Measure Torus)
  have hm : MeasurePreserving (fun x : Torus ↦ -x) m m := ⟨measurable_neg, Construction.even_measure⟩
  have h : EvenMeasure (weighted d) := by
    apply Measure.ext
    intro s hs
    rw [Measure.map_apply measurable_neg hs, weighted, withDensity_apply _ (measurable_neg hs),
      withDensity_apply _ hs]
    have hw : Measurable (fun x : Torus ↦ ENNReal.ofReal (window d x)) :=
      ENNReal.measurable_ofReal.comp (window_continuous d).measurable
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
  have hc : 0 < c := mul_pos (inv_pos.mpr (normalizer_pos hd)) (coeff_pos hd 0)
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
    rw [fsCoeff_localized, ENNReal.toReal_ofReal (inv_pos.mpr (normalizer_pos hd)).le, Complex.real_smul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hnorm]
    exact (mul_assoc _ _ _).le.trans (mul_le_mul_of_nonneg_left h (inv_pos.mpr (normalizer_pos hd)).le)
  apply Construction.not_summable_positiveCoeff_sq
  apply Summable.of_nonneg_of_le (fun j ↦ sq_nonneg _) _ (hs.mul_left (c^2)⁻¹)
  intro j
  rw [inv_mul_eq_div, le_div_iff₀ (sq_pos_of_pos hc), mul_comm, ← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg hc.le (norm_nonneg _)) (hle _) 2

/-- The closed arc of radius `d` in period-one coordinates. -/
def arc (d : ℝ) : Set Torus := ((↑) : ℝ → Torus) '' Icc (-d) d

private theorem window_support {d : ℝ} (hd' : d < 1/2) :
    Function.support (window d) = ((↑) : ℝ → Torus) '' Ioo (-d) d := by
  have hn (x : Torus) : x ∈ Function.support (window d) ↔ ‖x‖ < d := by
    change (max (d - ‖x‖) 0)^2 ≠ 0 ↔ _
    constructor
    · contrapose!
      intro h
      rw [max_eq_right (sub_nonpos.mpr h), zero_pow (by decide : 2 ≠ 0)]
    · intro h
      exact pow_ne_zero _ (ne_of_gt (lt_max_of_lt_left (sub_pos.mpr h)))
  ext x
  rw [hn]
  constructor
  · intro hx
    let y := AddCircle.equivIco 1 (-(1/2 : ℝ)) x
    have hy : ((y.val : ℝ) : Torus) = x := AddCircle.coe_equivIco
    have hbd : |y.val| ≤ 1/2 := abs_le.mpr ⟨y.property.1, by linarith [y.property.2]⟩
    rw [← hy, coe_norm hbd] at hx
    exact ⟨y.val, abs_lt.mp hx, hy⟩
  · rintro ⟨y, hy, rfl⟩
    have hy' := abs_lt.mpr hy
    rwa [coe_norm (hy'.le.trans hd'.le)]

theorem localized_support {d : ℝ} (hd : 0 < d) (hd' : d < 1/2) :
    (localized d).support = arc d := by
  let m := (Construction.μ : Measure Torus)
  let g (x : Torus) := ENNReal.ofReal (window d x)
  have hg : Measurable g := ENNReal.measurable_ofReal.comp (window_continuous d).measurable
  have hsc : ENNReal.ofReal (normalizer d)⁻¹ ≠ 0 := (ENNReal.ofReal_pos.mpr (inv_pos.mpr (normalizer_pos hd))).ne'
  have hnull (s : Set Torus) : localized d s = 0 ↔ m (Function.support (window d) ∩ s) = 0 := by
    rw [localized, Measure.smul_apply, smul_eq_mul, mul_eq_zero, or_iff_right hsc]
    exact (withDensity_apply_eq_zero hg).trans (by
      have he : {x | g x ≠ 0} = Function.support (window d) := by
        ext x
        change ENNReal.ofReal (window d x) ≠ 0 ↔ window d x ≠ 0
        simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]
        exact ⟨fun h ↦ h.ne', fun h ↦ lt_of_le_of_ne (window_nonneg d x) (fun he ↦ h he.symm)⟩
      rw [he])
  have hsupp : (localized d).support = closure (Function.support (window d)) := by
    apply le_antisymm
    · intro x hx
      by_contra hn
      have hU := isClosed_closure.isOpen_compl.mem_nhds hn
      have hz := (hnull _).mpr (show m (Function.support (window d) ∩ (closure (Function.support (window d)))ᶜ) = 0 by
        apply measure_mono_null (t := (∅ : Set Torus)) _ (measure_empty)
        exact fun x hx ↦ hx.2 (subset_closure hx.1))
      exact ((Measure.mem_support_iff_forall x).mp hx _ hU).ne' hz
    · apply closure_minimal _ (Measure.isClosed_support)
      intro x hx
      apply (Measure.mem_support_iff_forall x).mpr
      intro U hU
      apply pos_iff_ne_zero.mpr
      apply mt (hnull U).mp
      have hx' : x ∈ m.support := by change x ∈ (Construction.μ : Measure Torus).support; rw [Construction.support_measure]; trivial
      exact ((Measure.mem_support_iff_forall x).mp hx' _
        (inter_mem ((window_continuous d).isOpen_support.mem_nhds hx) hU)).ne'
  rw [hsupp, window_support hd']
  let f : ℝ → Torus := (↑)
  have hf : Continuous f := AddCircle.continuous_mk' 1
  change closure (f '' Ioo (-d) d) = f '' Icc (-d) d
  refine le_antisymm (closure_minimal (image_mono Ioo_subset_Icc_self) (isCompact_Icc.image hf).isClosed) ?_
  rw [← closure_Ioo (show -d ≠ d by linarith)]
  exact image_closure_subset_closure_image hf

private def representative (x : Torus) : ℝ := (AddCircle.equivIco 1 0 x).val

private theorem rep_mem (x : Torus) : representative x ∈ Ico (0 : ℝ) 1 := by
  simpa only [representative, zero_add] using (AddCircle.equivIco 1 0 x).property

private theorem rep_coe (x : Torus) : ((representative x : ℝ) : Torus) = x := AddCircle.coe_equivIco

/-- A periodic representative of the centered arc indicator. Its jumps
record precisely which of two adjacent short intervals contains a point. -/
private def saw (t : ℝ) (x : Torus) : ℝ := (⌊t - representative x⌋ : ℝ) + 1 - t

private theorem saw_eq (t : ℝ) (x : Torus) :
    saw t x = (primitiveArc (Int.fract t)).indicator (fun _ ↦ (1 : ℝ)) x - Int.fract t := by
  have hx := rep_mem x
  have hfrac := Int.fract_lt_one t
  have h0 := Int.fract_nonneg t
  have ht := Int.fract_add_floor t
  have hmem : x ∈ primitiveArc (Int.fract t) ↔ representative x ≤ Int.fract t := by
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hy' : y ∈ Ico (0 : ℝ) (0+1) := ⟨hy.1, by linarith [hy.2]⟩
      simp only [representative, AddCircle.equivIco_coe_eq hy']
      exact hy.2
    · intro h
      exact ⟨representative x, ⟨hx.1, h⟩, rep_coe x⟩
  by_cases h : representative x ≤ Int.fract t
  · have hf : ⌊t - representative x⌋ = ⌊t⌋ :=
      Int.floor_eq_iff.mpr ⟨by linarith, by linarith [hx.1]⟩
    rw [saw, hf, indicator_of_mem (hmem.mpr h)]
    linarith
  · have hf : ⌊t - representative x⌋ = ⌊t⌋ - 1 := by
      apply Int.floor_eq_iff.mpr
      push_cast
      constructor <;> linarith [hx.2]
    rw [saw, hf, indicator_of_notMem (fun hx ↦ h (hmem.mp hx))]
    push_cast
    linarith

private theorem saw_integrable (m : Measure Torus) [IsFiniteMeasure m] (t : ℝ) : Integrable (saw t) m := by
  have hA : MeasurableSet (primitiveArc (Int.fract t)) := (isCompact_Icc.image (AddCircle.continuous_mk' 1)).measurableSet
  simp_rw [show saw t = _ from funext (saw_eq t)]
  exact ((integrable_const (1 : ℝ)).indicator hA).sub (integrable_const _)

private theorem integral_saw (m : Measure Torus) [IsFiniteMeasure m] (θ : ℝ) :
    (∫ x, saw (θ / (2*π)) x ∂m) = primitive m θ := by
  let t := θ / (2*π)
  have hA : MeasurableSet (primitiveArc (Int.fract t)) := (isCompact_Icc.image (AddCircle.continuous_mk' 1)).measurableSet
  change (∫ x, saw t x ∂m) = m.real (primitiveArc (Int.fract t)) - m.real univ * Int.fract t
  simp_rw [saw_eq]
  rw [integral_sub ((integrable_const _).indicator hA) (integrable_const _), integral_indicator_const _ hA,
    integral_const, smul_eq_mul, smul_eq_mul, mul_one]

private def jump (t s : ℝ) (x : Torus) := saw (t+s) x + saw (t-s) x - 2 * saw t x

private theorem jump_integrable (m : Measure Torus) [IsFiniteMeasure m] (t s : ℝ) : Integrable (jump t s) m :=
  ((saw_integrable m _).add (saw_integrable m _)).sub ((saw_integrable m _).const_mul _)

private theorem integral_jump (m : Measure Torus) [IsFiniteMeasure m] (θ h : ℝ) :
    (∫ x, jump (θ/(2*π)) (h/(2*π)) x ∂m) = secondDifference (primitive m) θ h := by
  simp only [jump, ← add_div, ← sub_div]
  have hadd : Integrable (fun x ↦ saw ((θ+h)/(2*π)) x + saw ((θ-h)/(2*π)) x) m :=
    (saw_integrable m _).add (saw_integrable m _)
  have hmul : Integrable (fun x ↦ 2 * saw (θ/(2*π)) x) m := (saw_integrable m _).const_mul _
  rw [integral_sub hadd hmul, integral_add (saw_integrable m ((θ+h)/(2*π)))
    (saw_integrable m ((θ-h)/(2*π))), integral_const_mul]
  simp only [integral_saw, secondDifference]

private theorem jump_floor (t s : ℝ) (x : Torus) :
    jump t s x = ((⌊(t - representative x) + s⌋ + ⌊(t - representative x) - s⌋ -
      2 * ⌊t - representative x⌋ : ℤ) : ℝ) := by
  simp only [jump, saw, show t+s-representative x = (t-representative x)+s by ring,
    show t-s-representative x = (t-representative x)-s by ring]
  push_cast
  ring

private theorem jump_bound (t : ℝ) {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (x : Torus) :
    |jump t s x| ≤ 1 := by
  let z := t - representative x
  have hp := Int.floor_mono (show z ≤ z+s by linarith)
  have hp' := Int.floor_mono (show z+s ≤ z+1 by linarith)
  have hm := Int.floor_mono (show z-s ≤ z by linarith)
  have hm' := Int.floor_mono (show z-1 ≤ z-s by linarith)
  rw [Int.floor_add_one] at hp'
  rw [Int.floor_sub_one] at hm'
  rw [jump_floor]
  change |((⌊z+s⌋ + ⌊z-s⌋ - 2*⌊z⌋ : ℤ) : ℝ)| ≤ 1
  exact_mod_cast (show |⌊z+s⌋ + ⌊z-s⌋ - 2*⌊z⌋| ≤ 1 by rw [abs_le]; omega)

private theorem jump_zero (t s : ℝ) (hs : 0 ≤ s) (x : Torus) (hfar : s < dist x (t : Torus)) :
    jump t s x = 0 := by
  let z := t - representative x
  have near (k : ℤ) : dist x (t : Torus) ≤ |z-k| := by
    calc
      dist x (t : Torus) = ‖((z : ℝ) : Torus)‖ := by rw [dist_comm, dist_eq_norm, show (z : Torus) =
        (t : Torus) - x by dsimp only [z]; rw [AddCircle.coe_sub, rep_coe]]
      _ = |z - round z| := UnitAddCircle.norm_eq
      _ ≤ _ := round_le z k
  have h₁ := hfar.trans_le (near ⌊z⌋)
  have h₂ := hfar.trans_le (near (⌊z⌋+1))
  rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le z))] at h₁
  rw [Int.cast_add, Int.cast_one, abs_of_neg (sub_neg.mpr (Int.lt_floor_add_one z))] at h₂
  have hp : ⌊z+s⌋ = ⌊z⌋ := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
  have hm : ⌊z-s⌋ = ⌊z⌋ := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
  rw [jump_floor]
  change ((⌊z+s⌋ + ⌊z-s⌋ - 2*⌊z⌋ : ℤ) : ℝ) = 0
  rw [hp, hm, ← two_mul, sub_self, Int.cast_zero]

private theorem small_balls (m : Measure Torus) [IsFiniteMeasure m] [NullSingletonClass m]
    {ε : ℝ} (hε : 0 < ε) : ∃ η > 0, ∀ x, m.real (Metric.ball x η) < ε := by
  have openAt (x : Torus) := ({x} : Set Torus).exists_isOpen_lt_of_lt (μ := m) (ENNReal.ofReal ε)
    (by simpa only [measure_singleton] using ENNReal.ofReal_pos.mpr hε)
  choose U hmem hopen hmass using openAt
  have hcover : (univ : Set Torus) ⊆ ⋃ x, U x := fun x _ ↦ mem_iUnion.mpr ⟨x, hmem x (mem_singleton x)⟩
  obtain ⟨η, hη, H⟩ := lebesgue_number_lemma_of_metric isCompact_univ hopen hcover
  refine ⟨η, hη, fun x ↦ ?_⟩
  obtain ⟨i, hi⟩ := H x (mem_univ _)
  exact ENNReal.toReal_lt_of_lt_ofReal ((measure_mono hi).trans_lt (hmass i))

private def W (d : ℝ) (x : Torus) := (normalizer d)⁻¹ * window d x

private theorem W_bounds {d : ℝ} (hd : 0 < d) (x : Torus) :
    0 ≤ W d x ∧ W d x ≤ (normalizer d)⁻¹ * d^2 := by
  have h := (inv_pos.mpr (normalizer_pos hd)).le
  exact ⟨mul_nonneg h (window_nonneg _ _), mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (le_max_right _ _) (max_le (sub_le_self _ (norm_nonneg x)) hd.le) 2) h⟩

private theorem W_diff {d : ℝ} (hd : 0 < d) (x y : Torus) :
    |W d x - W d y| ≤ ((normalizer d)⁻¹ * (2*d)) * dist x y := by
  let a := max (d - ‖x‖) 0
  let b := max (d - ‖y‖) 0
  have hab : |a-b| ≤ dist x y := calc
    _ ≤ |(d-‖x‖) - (d-‖y‖)| := abs_max_sub_max_le_abs _ _ _
    _ = |‖x‖ - ‖y‖| := by rw [show d-‖x‖-(d-‖y‖) = -(‖x‖-‖y‖) by ring, abs_neg]
    _ ≤ _ := by simpa only [dist_eq_norm] using abs_norm_sub_norm_le x y
  have ha : a ≤ d := max_le (sub_le_self _ (norm_nonneg _)) hd.le
  have hb : b ≤ d := max_le (sub_le_self _ (norm_nonneg _)) hd.le
  change |(normalizer d)⁻¹ * a^2 - (normalizer d)⁻¹ * b^2| ≤ _
  rw [← mul_sub, sq_sub_sq, abs_mul, abs_of_pos (inv_pos.mpr (normalizer_pos hd)),
    abs_mul, abs_of_nonneg (show 0 ≤ a+b from add_nonneg (le_max_right _ _) (le_max_right _ _)), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr (normalizer_pos hd)).le
  exact mul_le_mul (by linarith : a+b ≤ 2*d) hab (abs_nonneg _) (by positivity)

private theorem localized_integral (d : ℝ) (hd : 0 < d) (f : Torus → ℝ) :
    (∫ x, f x ∂localized d) = ∫ x, W d x * f x ∂(Construction.μ : Measure Torus) := by
  have hw : Measurable (fun x ↦ ENNReal.ofReal (window d x)) :=
    ENNReal.measurable_ofReal.comp (window_continuous d).measurable
  rw [localized, integral_smul_measure, ENNReal.toReal_ofReal (inv_pos.mpr (normalizer_pos hd)).le,
    weighted, integral_withDensity_eq_integral_toReal_smul hw (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    smul_eq_mul, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by
    change (normalizer d)⁻¹ * ((ENNReal.ofReal (window d x)).toReal * f x) = W d x * f x
    rw [ENNReal.toReal_ofReal (window_nonneg _ _), W, mul_assoc])

private theorem primitive_error {d : ℝ} (hd : 0 < d) (θ h η : ℝ) (hh : 0 < h)
    (h₁ : h/(2*π) ≤ 1) (hη : h/(2*π) < η) :
    |secondDifference (primitive (localized d)) θ h -
      W d ((θ/(2*π) : ℝ) : Torus) * secondDifference (primitive Construction.μ) θ h| ≤
      ((normalizer d)⁻¹ * (2*d)) * (h/(2*π)) *
        (Construction.μ : Measure Torus).real (Metric.ball ((θ/(2*π) : ℝ) : Torus) η) := by
  let m := (Construction.μ : Measure Torus)
  let s := h/(2*π)
  let t := θ/(2*π)
  let J := jump t s
  let c := ((t : ℝ) : Torus)
  let E (x : Torus) := (W d x - W d c) * J x
  have hs : 0 ≤ s := div_nonneg hh.le (by positivity)
  have hJ : Integrable J m := jump_integrable _ _ _
  have hw : Continuous (W d) := (window_continuous d).const_mul _
  have hWJ : Integrable (fun x ↦ W d x * J x) m := hJ.bdd_mul hw.aestronglyMeasurable
    (ae_of_all m fun x ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (W_bounds hd x).1]; exact (W_bounds hd x).2)
  letI := localized_probability hd
  rw [← integral_jump (localized d), ← integral_jump (Construction.μ : Measure Torus), localized_integral d hd]
  change |(∫ x, W d x * J x ∂m) - W d c * (∫ x, J x ∂m)| ≤ _
  rw [← integral_const_mul, ← integral_sub hWJ (hJ.const_mul (W d c))]
  change |∫ x, W d x * J x - W d c * J x ∂m| ≤ _
  simp_rw [← sub_mul]
  change |∫ x, E x ∂m| ≤ _
  have zout (x : Torus) (hx : x ∉ Metric.ball c η) : E x = 0 := by
    have hdist : η ≤ dist x c := not_lt.mp hx
    exact mul_eq_zero_of_right _ (jump_zero t s hs x (hη.trans_le hdist))
  rw [← Real.norm_eq_abs, ← setIntegral_eq_integral_of_forall_compl_eq_zero zout]
  apply norm_setIntegral_le_of_norm_le_const (measure_lt_top m _)
  intro x _
  by_cases hx : dist x c ≤ s
  · change ‖(W d x - W d c) * J x‖ ≤ _
    rw [Real.norm_eq_abs, abs_mul]
    calc
      _ ≤ (((normalizer d)⁻¹ * (2*d)) * s) * 1 :=
        mul_le_mul ((W_diff hd x c).trans (mul_le_mul_of_nonneg_left hx
          (mul_nonneg (inv_pos.mpr (normalizer_pos hd)).le (by positivity))))
          (jump_bound t hs h₁ x) (abs_nonneg _) (by dsimp [s]; positivity [normalizer_pos hd])
      _ = _ := mul_one _
  · change ‖(W d x - W d c) * jump t s x‖ ≤ _
    rw [jump_zero t s hs x (lt_of_not_ge hx), mul_zero, norm_zero]
    positivity [normalizer_pos hd]

theorem localized_littleZygmund {d : ℝ} (hd : 0 < d) : LittleZygmund (localized d) := by
  refine ⟨localized_atomless _, ?_⟩
  intro ε hε
  let B := (normalizer d)⁻¹ * d^2
  let K := (normalizer d)⁻¹ * (2*d)
  have hB : 0 < B := mul_pos (inv_pos.mpr (normalizer_pos hd)) (sq_pos_of_pos hd)
  have hK : 0 < K := mul_pos (inv_pos.mpr (normalizer_pos hd)) (by positivity)
  have hπ : 0 < 2 * π := by positivity
  obtain ⟨δ, hδ, hbase⟩ := Construction.littleZygmund_measure.2 (ε/(2*B)) (by positivity)
  letI := Construction.nullSingleton_measure
  obtain ⟨η, hη, hball⟩ := small_balls (Construction.μ : Measure Torus)
    (ε := ε*(2*π)/(2*K)) (by positivity)
  refine ⟨min δ (min (2*π) ((2*π)*η)), lt_min hδ (lt_min hπ (mul_pos hπ hη)), ?_⟩
  intro θ h hh hsmall
  obtain ⟨hδ', hsmall'⟩ := lt_min_iff.mp hsmall
  obtain ⟨hπ', hη'⟩ := lt_min_iff.mp hsmall'
  let c := ((θ/(2*π) : ℝ) : Torus)
  let A := secondDifference (primitive Construction.μ) θ h
  let D := secondDifference (primitive (localized d)) θ h
  have herr := primitive_error hd θ h η hh ((div_le_one hπ).mpr hπ'.le)
    ((div_lt_iff₀ hπ).mpr (by linarith))
  change |D - W d c * A| ≤ K * (h/(2*π)) * _ at herr
  have he : |D - W d c * A| ≤ ε/2 * h := by
    refine herr.trans ((mul_le_mul_of_nonneg_left (hball c).le
      (mul_nonneg hK.le (div_nonneg hh.le hπ.le))).trans_eq ?_)
    field_simp [hK.ne', Real.pi_ne_zero]
    <;> ring
  have ha : |W d c * A| ≤ ε/2 * h := by
    rw [abs_mul, abs_of_nonneg (W_bounds hd c).1]
    refine (mul_le_mul (W_bounds hd c).2 (hbase θ h hh hδ') (abs_nonneg A) hB.le).trans_eq ?_
    change B * (ε/(2*B)*h) = _
    field_simp [hB.ne']
    <;> ring
  change |D| ≤ ε * h
  have htri := abs_add_le (D-W d c*A) (W d c*A)
  rw [sub_add_cancel] at htri
  linarith

/-- The radius in the corollary is in radians. The support in the
period-one torus is the image of the corresponding closed real interval. -/
theorem exists_localized {δ : ℝ} (hδ : 0 < δ) (hπ : δ < π) :
    ∃ ν : Measure Torus, IsProbabilityMeasure ν ∧ EvenMeasure ν ∧ ν.MutuallySingular haar ∧
      NullSingletonClass ν ∧ ν.support = arc (δ / (2*π)) ∧ NonnegCoefficients ν ∧
      (∀ n : ℤ, 0 < (fsCoeff ν n).re) ∧ LittleZygmund ν ∧
      ¬ Summable (fun j ↦ Paper.positiveCoeff ν j ^ 2) := by
  let d := δ / (2*π)
  have hd : 0 < d := div_pos hδ (by positivity)
  have hd' : d < 1/2 := (div_lt_iff₀ (by positivity : 0 < 2*π)).mpr (by linarith)
  exact ⟨localized d, localized_probability hd, localized_even _, localized_singular _, localized_atomless _,
    localized_support hd hd', localized_nonnegCoefficients hd hd', localized_coeff_pos hd hd',
    localized_littleZygmund hd, not_summable_localized_sq hd hd'⟩

end Holland.Counterexample.Localization
