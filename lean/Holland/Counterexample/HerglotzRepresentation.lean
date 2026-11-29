-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Holland.Counterexample.FourierLimit
public import Holland.Counterexample.HardyTwo
public import Holland.Counterexample.BlochConverse
import all Holland.Counterexample.HardyTwo
import all Holland.Counterexample.WeakLimit
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Tactic

/-! # Herglotz representation of every normalized positive-real holomorphic function

The real part of the radial trace gives a probability whose nth coefficient
is half the nth Taylor coefficient times the radius to the nth power.
Compactness gives the boundary law; character uniqueness identifies it.
-/

@[expose] public noncomputable section

namespace Holland.Counterexample.HerglotzRepresentation

open MeasureTheory Filter Set
open scoped Topology ComplexConjugate ENNReal

local instance : IsProbabilityMeasure haar := by unfold haar; infer_instance

def trace (F : ℂ → ℂ) (r : ℝ) (t : Torus) := F ((r:ℂ) * fourier 1 t)

theorem trace_continuous {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F disc)
    {r : ℝ} (hr : r ∈ Ico 0 1) : Continuous (trace F r) :=
  hF.continuousOn.comp_continuous (continuous_const.mul (fourier 1).continuous) (radialPoint_mem hr)

def traceLaw (F : ℂ → ℂ) (r : ℝ) : Measure Torus :=
  haar.withDensity (fun t => ENNReal.ofReal (trace F r t).re)

theorem real_coeff (f : Torus → ℂ) (hf : Continuous f) (n : ℤ) :
    fourierCoeff (fun t => ((f t).re : ℂ)) n =
      (fourierCoeff f n + conj (fourierCoeff f (-n))) / 2 := by
  have hin (j : ℤ) : Integrable (fun t => fourier j t * f t) haar :=
    ((fourier j).continuous.mul hf).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hconj : Integrable (fun t => conj (fourier n t * f t)) haar :=
    (Complex.continuous_conj.comp ((fourier n).continuous.mul hf)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have he (t : Torus) : fourier (-n) t * ((f t).re : ℂ) =
      (fourier (-n) t * f t + conj (fourier n t * f t)) / 2 := by
    rw [Complex.re_eq_add_conj, map_mul, ← fourier_neg]
    ring
  change (∫ t, fourier (-n) t * ((f t).re : ℂ) ∂haar) =
    ((∫ t, fourier (-n) t * f t ∂haar) + conj (∫ t, fourier (- -n) t * f t ∂haar)) / 2
  simp only [he, neg_neg, integral_div, integral_add (hin _) hconj, integral_conj]

theorem traceLaw_fourier {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F disc)
    (hpos : ∀ z ∈ disc, 0 < (F z).re) {r : ℝ} (hr : r ∈ Ico 0 1) (n : ℤ) :
    fsCoeff (traceLaw F r) n = fourierCoeff (fun t => ((trace F r t).re : ℂ)) n := by
  rw [fsCoeff, traceLaw, integral_withDensity_eq_integral_toReal_smul
    (f := fun t : Torus => ENNReal.ofReal (trace F r t).re)
    (ENNReal.measurable_ofReal.comp (Complex.continuous_re.comp (trace_continuous hF hr)).measurable)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards with t
  have hp : 0 ≤ (trace F r t).re := (hpos _ (radialPoint_mem hr t)).le
  rw [ENNReal.toReal_ofReal hp, Complex.real_smul]
  exact mul_comm _ _

theorem traceLaw_coeff_succ {F : ℂ → ℂ} {a : ℕ → ℂ} (hF : DifferentiableOn ℂ F disc)
    (ha : HasTaylorCoefficients F a) (hpos : ∀ z ∈ disc, 0 < (F z).re)
    {r : ℝ} (hr : r ∈ Ico 0 1) (j : ℕ) :
    fsCoeff (traceLaw F r) ((j+1:ℕ):ℤ) = a (j+1) * (r:ℂ)^(j+1) / 2 := by
  rw [traceLaw_fourier hF hpos hr, real_coeff _ (trace_continuous hF hr)]
  have he : fourierCoeff (trace F r) = radialCoeff a r := fourierCoeff_radialTrace ha hr
  rw [he]
  change (a (j+1) * (r:ℂ)^(j+1) + conj 0) / 2 = _
  simp only [map_zero, add_zero]

theorem traceLaw_probability {F : ℂ → ℂ} {a : ℕ → ℂ} (hF : DifferentiableOn ℂ F disc)
    (ha : HasTaylorCoefficients F a) (h0 : a 0 = 1) (hpos : ∀ z ∈ disc, 0 < (F z).re)
    {r : ℝ} (hr : r ∈ Ico 0 1) : IsProbabilityMeasure (traceLaw F r) := by
  have hcont := Complex.continuous_re.comp (trace_continuous hF hr)
  have hint : Integrable (fun t => (trace F r t).re) haar :=
    hcont.integrable_of_hasCompactSupport (.of_compactSpace _)
  have ht : (∫ t, trace F r t ∂haar) = 1 := by
    have he := congrFun (fourierCoeff_radialTrace ha hr) (0 : ℤ)
    change (∫ t, fourier (-0) t * trace F r t ∂haar) = a 0 * (r:ℂ)^0 at he
    simpa only [neg_zero,fourier_zero,one_mul,h0,pow_zero] using he
  have hreal : (∫ t, (trace F r t).re ∂haar) = (∫ t, trace F r t ∂haar).re :=
    integral_re ((trace_continuous hF hr).integrable_of_hasCompactSupport (.of_compactSpace _))
  constructor
  rw [traceLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun t => (hpos _ (radialPoint_mem hr t)).le),
    hreal, ht]
  norm_num

theorem taylor_of_holomorphic (F : ℂ → ℂ) (hF : DifferentiableOn ℂ F disc) :
    HasTaylorCoefficients F (fun n => (n.factorial:ℂ)⁻¹ * iteratedDeriv n F 0) := by
  intro z hz
  apply (Complex.hasSum_taylorSeries_on_ball hF hz).congr_fun
  intro n
  simp only [smul_eq_mul,sub_zero]
  ring

theorem coefficients_unique {F K : ℂ → ℂ} {a b : ℕ → ℂ}
    (hF : HasTaylorCoefficients F a) (hK : HasTaylorCoefficients K b)
    (he : EqOn F K disc) (n : ℕ) : a n = b n := by
  let r : ℝ := 1/2
  have hr : r ∈ Ico 0 1 := by norm_num [r]
  have htrace : trace F r = trace K r := funext fun x => he (radialPoint_mem hr x)
  have hf : fourierCoeff (trace F r) = radialCoeff a r := fourierCoeff_radialTrace hF hr
  have hk : fourierCoeff (trace K r) = radialCoeff b r := fourierCoeff_radialTrace hK hr
  rw [htrace,hk] at hf
  have hn := congrFun hf (n : ℤ)
  change b n * (r:ℂ)^n = a n * (r:ℂ)^n at hn
  exact mul_right_cancel₀ (pow_ne_zero n (by norm_num [r])) hn.symm

theorem exists_unique_of_taylor {F : ℂ → ℂ} {a : ℕ → ℂ} (hF : DifferentiableOn ℂ F disc)
    (ha : HasTaylorCoefficients F a) (h0 : a 0 = 1) (hpos : ∀ z ∈ disc, 0 < (F z).re) :
    ∃! ν : ProbabilityMeasure Torus, EqOn F (herglotz ν) disc := by
  let r := BlochConverse.sampleRadius
  have hr (k : ℕ) : r k ∈ Ico 0 1 :=
    ⟨by exact le_trans (by norm_num) (BlochConverse.sample_bounds k).1, (BlochConverse.sample_bounds k).2⟩
  let P (k : ℕ) : ProbabilityMeasure Torus :=
    ⟨traceLaw F (r k), traceLaw_probability hF ha h0 hpos (hr k)⟩
  let ν := weakLimit P
  have hc (n : ℕ) : fsCoeff ν ((n+1:ℕ):ℤ) = a (n+1)/2 := by
    have hm := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).1
      (tendsto_weakLimit P) (BoundedContinuousFunction.mkOfCompact (fourier (-((n+1:ℕ):ℤ))))
    change Tendsto (fun k => fsCoeff (P k) ((n+1:ℕ):ℤ)) (↑tailU : Filter ℕ)
      (𝓝 (fsCoeff ν ((n+1:ℕ):ℤ))) at hm
    apply tendsto_nhds_unique hm
    have ht : Tendsto (fun k => (r k:ℂ)) atTop (𝓝 1) := by
      simpa only [r,Function.comp_def, Complex.ofReal_one] using Complex.continuous_ofReal.continuousAt.tendsto.comp BlochConverse.sample_tendsto
    have he : Tendsto (fun k => a (n+1) * (r k:ℂ)^(n+1) / 2) atTop (𝓝 (a (n+1)/2)) := by
      simpa using ((ht.pow (n+1)).const_mul (a (n+1))).div_const 2
    exact (he.congr (fun k => (traceLaw_coeff_succ hF ha hpos (hr k) n).symm)).mono_left (Ultrafilter.of_le _)
  have heq : EqOn F (herglotz ν) disc := by
    intro z hz
    apply (ha z hz).unique
    apply (herglotz_taylor (ν : Measure Torus) z hz).congr_fun
    intro n
    cases n with
    | zero => simp [h0]
    | succ n => simp only [Nat.succ_ne_zero, if_false, hc]; ring
  refine ⟨ν,heq,?_⟩
  intro ν' he'
  apply probability_ext_fourier
  have hp (j : ℕ) : fsCoeff ν' ((j+1:ℕ):ℤ) = fsCoeff ν ((j+1:ℕ):ℤ) := by
    have h := coefficients_unique (herglotz_taylor (ν' : Measure Torus)) (herglotz_taylor (ν : Measure Torus))
      (he'.symm.trans heq) (j+1)
    simp only [Nat.succ_ne_zero, if_false] at h
    exact mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0) h
  intro n
  cases n with
  | ofNat n => cases n with
    | zero => simp [fsCoeff_zero]
    | succ j => exact hp j
  | negSucc j =>
    change fsCoeff ν' (-((j+1:ℕ):ℤ)) = fsCoeff ν (-((j+1:ℕ):ℤ))
    rw [Estimates.fsCoeff_neg, Estimates.fsCoeff_neg, hp]

theorem exists_unique (F : ℂ → ℂ) (hF : DifferentiableOn ℂ F disc) (h0 : F 0 = 1)
    (hpos : ∀ z ∈ disc, 0 < (F z).re) :
    ∃! ν : ProbabilityMeasure Torus, EqOn F (herglotz ν) disc :=
  exists_unique_of_taylor hF (taylor_of_holomorphic F hF) (by simp [h0]) hpos

end Holland.Counterexample.HerglotzRepresentation
