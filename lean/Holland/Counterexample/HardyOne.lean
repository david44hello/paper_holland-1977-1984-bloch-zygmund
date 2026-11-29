-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Holland.Counterexample.ACCompletion
public import Holland.Counterexample.HerglotzRepresentation
public import Holland.Counterexample.Bloch
public import Mathlib.Analysis.RCLike.Sqrt
import all Holland.Counterexample.HardyTwo
import all Holland.Counterexample.ACCompletion
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Tactic

/-! # The Hardy H¹ obstruction for singular Herglotz transforms

A bound for the radial L¹ means gives a radial L² bound for the
holomorphic principal square root. Its boundary trace can be squared in
L¹. The real parts determine the limiting measure by their Fourier
coefficients, giving absolute continuity with respect to Haar measure.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Set
open scoped Topology ENNReal ComplexConjugate

namespace Holland.Paper

def radialOne (F : ℂ → ℂ) (r : ℝ) : ℝ := ∫ x : Torus, ‖F ((r : ℂ) * fourier 1 x)‖ ∂haar

def HardyOne (F : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ F disc ∧ BddAbove (radialOne F '' Ico 0 1)

end Holland.Paper

namespace Holland.Counterexample.HardyOne

open ACCompletion HerglotzRepresentation

theorem radial_cont {G : ℂ → ℂ} (hG : ContinuousOn G disc) {r : ℝ} (hr : r ∈ Ico 0 1) :
    Continuous (fun x : Torus ↦ G ((r : ℂ) * fourier 1 x)) :=
  hG.comp_continuous (continuous_const.mul (fourier 1).continuous) (radialPoint_mem hr)

def radialL2 (G : ℂ → ℂ) (hG : ContinuousOn G disc) (r : ℝ) : Boundary :=
  if hr : r ∈ Ico 0 1 then ContinuousMap.toLp 2 circleMeasure ℂ
    (⟨_, radial_cont hG hr⟩ : C(Torus, ℂ)) else 0

private theorem radialL2_ae {G : ℂ → ℂ} (hG : ContinuousOn G disc) {r : ℝ} (hr : r ∈ Ico 0 1) :
    ⇑(radialL2 G hG r) =ᵐ[circleMeasure] fun x ↦ G ((r : ℂ) * fourier 1 x) := by
  rw [radialL2, dite_eq_left hr]
  exact ContinuousMap.coeFn_toLp circleMeasure (p := 2) (𝕜 := ℂ)
    (⟨_, radial_cont hG hr⟩ : C(Torus, ℂ))

/-- Bessel on each radius followed by the limit of each finite sum.
Continuity comes from holomorphy even before the coefficients are bounded. -/
private theorem taylor_square_summable {G : ℂ → ℂ} {a : ℕ → ℂ} (hG : ContinuousOn G disc)
    (ha : HasTaylorCoefficients G a) (hB : BddAbove (Paper.radialSquare G '' Ico 0 1)) :
    Summable (fun n ↦ ‖a n‖^2) := by
  obtain ⟨B, hB⟩ := hB
  apply summable_of_sum_range_le (c := B) (fun n ↦ sq_nonneg _)
  intro N
  let p (r : ℝ) := ∑ n ∈ Finset.range N, (‖a n‖ * r^n)^2
  have hp : Continuous p := continuous_finsetSum _ fun n _ ↦
    (continuous_const.mul (continuous_id.pow n)).pow 2
  have ht : p 1 ≤ B := by
    apply le_of_tendsto (show Tendsto p (𝓝[<] (1 : ℝ)) (𝓝 (p 1)) from
      hp.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    filter_upwards [Ico_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with r hr
    have h := parseval_continuous (radial_cont hG hr)
    rw [fourierCoeff_radialTrace ha hr] at h
    calc
      p r = ∑ k ∈ (Finset.range N).map (Nat.castEmbedding : ℕ ↪ ℤ), ‖radialCoeff a r k‖^2 := by
        rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        change (‖a n‖ * r^n)^2 = ‖a n * (r : ℂ)^n‖^2
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr.1]
      _ ≤ ∑' k : ℤ, ‖radialCoeff a r k‖^2 := h.summable.sum_le_tsum _ (fun _ _ ↦ sq_nonneg _)
      _ = Paper.radialSquare G r := h.tsum_eq
      _ ≤ B := hB ⟨r, hr, rfl⟩
  simpa [p] using ht

private def extendCoeff (a : ℕ → ℂ) : ℤ → ℂ
  | .ofNat n => a n
  | .negSucc _ => 0

private theorem boundary_from_coeff {a : ℕ → ℂ} (ha : Summable (fun n ↦ ‖a n‖^2)) :
    ∃ g : Boundary, ∀ k, fourierCoeff g k = extendCoeff a k := by
  have hs : Summable (fun k : ℤ ↦ ‖extendCoeff a k‖^2) := by
    apply Summable.of_nat_of_neg_add_one
    · exact ha
    · change Summable (fun _ : ℕ ↦ ‖(0 : ℂ)‖^2)
      simp
  let b : lp (fun _ : ℤ ↦ ℂ) 2 := ⟨extendCoeff a, memℓp_gen (by simpa using hs)⟩
  let basis := @fourierBasis (1 : ℝ) (inferInstance : Fact ((0 : ℝ) < 1))
  refine ⟨basis.repr.symm b, fun k ↦ ?_⟩
  rw [← fourierBasis_repr]
  exact congrArg (fun c : lp (fun _ : ℤ ↦ ℂ) 2 ↦ c k) (basis.repr.apply_symm_apply b)

theorem hardyTwo_trace {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G disc)
    (hB : BddAbove (Paper.radialSquare G '' Ico 0 1)) :
    ∃ g : Boundary, Tendsto (radialL2 G hG.continuousOn) (𝓝[<] 1) (𝓝 g) := by
  let a (n : ℕ) := (n.factorial : ℂ)⁻¹ * iteratedDeriv n G 0
  have ha : HasTaylorCoefficients G a := taylor_of_holomorphic G hG
  obtain ⟨g, hg⟩ := boundary_from_coeff (taylor_square_summable hG.continuousOn ha hB)
  have hnat (n : ℕ) : fourierCoeff g (n : ℤ) = a n := hg _
  have he (z : ℂ) (hz : z ∈ disc) : diskFunction g z = G z := by
    change (∑' n : ℕ, fourierCoeff g (n : ℤ) * z^n) = G z
    simp_rw [hnat]
    exact (ha z hz).tsum_eq
  have hneg (k : ℤ) (hk : k < 0) : fourierCoeff g k = 0 := by
    rw [hg]
    cases k with
    | ofNat n => exact False.elim ((Int.natCast_nonneg n).not_gt hk)
    | negSucc n => rfl
  have ht : Tendsto (fun r ↦ ‖radialL2 G hG.continuousOn r - g‖^2) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    apply (radial_trace g hneg).congr'
    filter_upwards [Ico_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with r hr
    rw [← integral_sq_eq_norm_sq]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (radialL2 G hG.continuousOn r) g, radialL2_ae hG.continuousOn hr]
      with x hsub hx
    change ‖diskFunction g ((r : ℂ) * fourier 1 x) - g x‖^2 = ‖(radialL2 G hG.continuousOn r - g) x‖^2
    rw [hsub, Pi.sub_apply, hx, he _ (radialPoint_mem hr x)]
  refine ⟨g, tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero, dist_eq_norm] using
    Real.continuous_sqrt.continuousAt.tendsto.comp ht

/-- The holomorphic square, as a complex L¹ class. -/
def complexSquare (g : Boundary) : Lp ℂ 1 circleMeasure :=
  (ContinuousLinearMap.mul ℂ ℂ).holder 1 g g

theorem complexSquare_ae (g : Boundary) :
    ⇑(complexSquare g) =ᵐ[circleMeasure] fun t ↦ g t ^ 2 := by
  filter_upwards [(ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 1) g g] with t ht
  simpa only [complexSquare, sq, ContinuousLinearMap.mul_apply'] using ht

theorem continuous_complexSquare : Continuous complexSquare :=
  ((ContinuousLinearMap.mul ℂ ℂ).holderL circleMeasure 2 2 1).continuous₂.comp₂ continuous_id continuous_id

private def positiveReal (v : Lp ℂ 1 circleMeasure) : RealL1 :=
  Lp.posPart (Complex.reCLM.compLpL 1 circleMeasure v)

private theorem continuous_positiveReal : Continuous positiveReal :=
  Lp.continuous_posPart.comp (Complex.reCLM.compLpL 1 circleMeasure).continuous

private theorem positiveReal_ae (v : Lp ℂ 1 circleMeasure) :
    ⇑(positiveReal v) =ᵐ[circleMeasure] fun x ↦ max (v x).re 0 := by
  filter_upwards [Lp.coeFn_posPart (Complex.reCLM.compLpL 1 circleMeasure v),
    Complex.reCLM.coeFn_compLpL (p := 1) (μ := circleMeasure) v] with t ht hu
  exact ht.trans (congrArg (fun s : ℝ ↦ max s 0) hu)

private theorem fourierL1 (v : RealL1) (n : ℤ) :
    coeffL1 n v = fourierCoeff (fun x ↦ (v x : ℂ)) n := by
  change (ContinuousLinearMap.lsmul ℝ ℝ (E := ℂ)).lpPairing circleMeasure 1 ∞
    v (fourierLp ∞ (-n)) = _
  rw [ContinuousLinearMap.lpPairing_eq_integral]
  unfold fourierCoeff
  apply integral_congr_ae
  filter_upwards [coeFn_fourierLp (T := (1 : ℝ)) ∞ (-n)] with x hx
  rw [ContinuousLinearMap.lsmul_apply, hx, Complex.real_smul, smul_eq_mul, mul_comm]

private def boundaryLaw (v : RealL1) : Measure Torus :=
  circleMeasure.withDensity fun x ↦ ENNReal.ofReal (v x)

private theorem boundaryLaw_fsCoeff (v : RealL1) (hv : ∀ᵐ x ∂circleMeasure, 0 ≤ v x) (n : ℤ) :
    fsCoeff (boundaryLaw v) n = coeffL1 n v := by
  have hm : AEMeasurable (fun x ↦ ENNReal.ofReal (v x)) circleMeasure :=
    ENNReal.measurable_ofReal.comp_aemeasurable (L1.integrable_coeFn v).aemeasurable
  rw [fourierL1, fsCoeff, boundaryLaw, integral_withDensity_eq_integral_toReal_smul₀ hm
    (ae_of_all circleMeasure fun _ ↦ ENNReal.ofReal_lt_top)]
  unfold fourierCoeff
  apply integral_congr_ae
  filter_upwards [hv] with t ht
  rw [ENNReal.toReal_ofReal ht, Complex.real_smul, smul_eq_mul, mul_comm]

private theorem sqrt_squared (z : ℂ) : (Complex.sqrt z)^2 = z :=
  Complex.cpow_nat_inv_pow z (by decide : (2 : ℕ) ≠ 0)

/-- The L² trace of the principal square root and strong L¹ convergence
of its complex squares, whose radial representatives equal the original
holomorphic function. -/
theorem squareRoot_trace {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F disc)
    (hp : ∀ z ∈ disc, 0 < (F z).re) (hB : BddAbove (Paper.radialOne F '' Ico 0 1)) :
    ∃ (hG : ContinuousOn (fun z ↦ Complex.sqrt (F z)) disc) (g : Boundary),
      Tendsto (radialL2 (fun z ↦ Complex.sqrt (F z)) hG) (𝓝[<] 1) (𝓝 g) ∧
      Tendsto (fun r ↦ complexSquare (radialL2 (fun z ↦ Complex.sqrt (F z)) hG r))
        (𝓝[<] 1) (𝓝 (complexSquare g)) := by
  let G (z : ℂ) := Complex.sqrt (F z)
  have hG : DifferentiableOn ℂ G disc := Complex.differentiableOn_sqrt.comp hF
    (fun z hz ↦ Complex.mem_slitPlane_iff.mpr (Or.inl (hp z hz)))
  have hn (z : ℂ) : ‖G z‖^2 = ‖F z‖ := by rw [← norm_pow, show G z ^ 2 = F z from sqrt_squared _]
  have he : Paper.radialSquare G = Paper.radialOne F := by
    funext r
    unfold Paper.radialSquare Paper.radialOne
    simp only [hn]
  obtain ⟨g, ht⟩ := hardyTwo_trace hG (he.symm ▸ hB)
  exact ⟨hG.continuousOn, g, ht, continuous_complexSquare.continuousAt.tendsto.comp ht⟩

/-- Coefficient test for the normalized radial Herglotz law. -/
theorem fsCoeff_traceLaw_herglotz (m : Measure Torus) [IsProbabilityMeasure m] {r : ℝ}
    (hr : r ∈ Ico 0 1) (n : ℤ) :
    fsCoeff (traceLaw (herglotz m) r) n = (r : ℂ)^n.natAbs * fsCoeff m n := by
  have hpos (z : ℂ) (hz : z ∈ disc) : 0 < (herglotz m z).re := herglotz_re_pos m hz
  have hp (j : ℕ) : fsCoeff (traceLaw (herglotz m) r) ((j+1 : ℕ) : ℤ) =
      (r : ℂ)^(j+1) * fsCoeff m ((j+1 : ℕ) : ℤ) := by
    rw [traceLaw_coeff_succ (differentiableOn_herglotz m) (herglotz_taylor m) hpos hr j]
    simp only [Nat.succ_ne_zero, ite_false]
    ring
  cases n with
  | ofNat n =>
    cases n with
    | zero =>
      letI : IsProbabilityMeasure (traceLaw (herglotz m) r) :=
        traceLaw_probability (differentiableOn_herglotz m) (herglotz_taylor m) (by simp) hpos hr
      change fsCoeff _ 0 = (r : ℂ)^0 * fsCoeff m 0
      simp only [fsCoeff_zero, pow_zero, one_mul]
    | succ j => exact hp j
  | negSucc j =>
    change fsCoeff _ (-((j+1 : ℕ) : ℤ)) = (r : ℂ)^(j+1) * fsCoeff m (-((j+1 : ℕ) : ℤ))
    rw [Estimates.fsCoeff_neg, hp, Estimates.fsCoeff_neg, map_mul, map_pow, Complex.conj_ofReal]

/-- For a probability measure, a bounded radial L¹ mean of the Herglotz
transform forces absolute continuity with respect to normalized Haar measure. -/
theorem absolutelyContinuous_of_bddAbove_radialOne (m : Measure Torus) [IsProbabilityMeasure m]
    (hB : BddAbove (Paper.radialOne (herglotz m) '' Ico 0 1)) : m ≪ haar := by
  let F := herglotz m
  let G (z : ℂ) := Complex.sqrt (F z)
  have hpos (z : ℂ) (hz : z ∈ disc) : 0 < (F z).re := herglotz_re_pos m hz
  obtain ⟨hG, g, _, hs⟩ := squareRoot_trace (differentiableOn_herglotz m) hpos hB
  let v := positiveReal (complexSquare g)
  let ν := boundaryLaw v
  have hv : ∀ᵐ x ∂circleMeasure, 0 ≤ v x :=
    (positiveReal_ae (complexSquare g)).mono fun x hx ↦ hx.ge.trans' (le_max_right _ _)
  have hcoeff (n : ℤ) : fsCoeff ν n = fsCoeff m n := by
    rw [show fsCoeff ν n = coeffL1 n v from boundaryLaw_fsCoeff v hv n]
    have hlim := (coeffL1 n).continuous.continuousAt.tendsto.comp
      (continuous_positiveReal.continuousAt.tendsto.comp hs)
    apply tendsto_nhds_unique hlim
    have hrpow : Tendsto (fun r : ℝ ↦ (r : ℂ)^n.natAbs * fsCoeff m n) (𝓝[<] 1) (𝓝 (fsCoeff m n)) := by
      have hc : Continuous (fun r : ℝ ↦ (r : ℂ)^n.natAbs * fsCoeff m n) := by fun_prop
      simpa using (hc.continuousAt (x := 1)).tendsto.mono_left nhdsWithin_le_nhds
    apply hrpow.congr'
    filter_upwards [Ico_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with r hr
    let u := radialL2 G hG r
    have he : (fun x ↦ ((positiveReal (complexSquare u) x : ℝ) : ℂ)) =ᵐ[circleMeasure]
        fun x ↦ ((trace F r x).re : ℂ) := by
      filter_upwards [positiveReal_ae (complexSquare u), complexSquare_ae u, radialL2_ae hG hr]
        with x h₁ h₂ h₃
      change positiveReal (complexSquare u) x = max ((complexSquare u) x).re 0 at h₁
      change complexSquare u x = u x ^ 2 at h₂
      change u x = G ((r : ℂ) * fourier 1 x) at h₃
      change (↑(positiveReal (complexSquare u) x) : ℂ) = ((F ((r : ℂ) * fourier 1 x)).re : ℂ)
      rw [h₁, h₂, h₃, show G ((r : ℂ) * fourier 1 x)^2 = F _ from sqrt_squared _,
        max_eq_left (hpos _ (radialPoint_mem hr x)).le]
    change (r : ℂ)^n.natAbs * fsCoeff m n = coeffL1 n (positiveReal (complexSquare u))
    calc
      _ = fsCoeff (traceLaw F r) n := (fsCoeff_traceLaw_herglotz m hr n).symm
      _ = fourierCoeff (fun x ↦ ((trace F r x).re : ℂ)) n :=
        traceLaw_fourier (differentiableOn_herglotz m) hpos hr n
      _ = _ := (congrFun (fourierCoeff_congr_ae he) n).symm.trans (fourierL1 _ n).symm
  letI : IsFiniteMeasure ν := isFiniteMeasure_withDensity_ofReal (L1.integrable_coeFn v).2
  have hz := congrArg Complex.re ((hcoeff 0).trans (fsCoeff_zero m))
  have hn : IsProbabilityMeasure ν := isProbabilityMeasure_iff_real.mpr (by
    simpa only [fsCoeff, neg_zero, fourier_zero, integral_const, Complex.real_smul, mul_one,
      Complex.ofReal_re, Complex.one_re] using hz)
  let νp : ProbabilityMeasure Torus := ⟨ν, hn⟩
  have heq : νp = m.toProbabilityMeasure := probability_ext_fourier hcoeff
  have heqm : ν = m := congrArg (fun p : ProbabilityMeasure Torus ↦ (p : Measure Torus)) heq
  rw [← heqm]
  exact withDensity_absolutelyContinuous _ _

end Holland.Counterexample.HardyOne

namespace Holland.Counterexample.Construction

theorem unbounded_radialOne_herglotz : ¬ BddAbove (Paper.radialOne (herglotz μ) '' Ico 0 1) := by
  intro hb
  have hz := Measure.eq_zero_of_absolutelyContinuous_of_mutuallySingular
    (HardyOne.absolutelyContinuous_of_bddAbove_radialOne μ hb) singular_measure
  have hu : (μ : Measure Torus) univ = 1 := measure_univ
  rw [hz] at hu
  simp at hu

theorem not_hardyOne_herglotz : ¬ Paper.HardyOne (herglotz μ) :=
  fun h ↦ unbounded_radialOne_herglotz h.2

end Holland.Counterexample.Construction
