-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Holland.Counterexample.AnalyticFactor
public import Holland.Counterexample.HardyTwo
public import Mathlib.MeasureTheory.Function.Holder
import all Holland.Counterexample.HardyTwo
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic

/-! # Completing analytic Laurent polynomials on the circle

The square map is continuous from complex L² to real L¹ by Hölder.
Fourier coordinates of the L² limit give the disk power series. Parseval
controls the radial means and identifies the L² boundary trace.
-/

@[expose] public noncomputable section

namespace Holland.Counterexample.ACCompletion

open MeasureTheory Filter Set
open scoped Topology ENNReal

abbrev circleMeasure : Measure Torus := AddCircle.haarAddCircle
abbrev Boundary := Lp ℂ 2 circleMeasure
abbrev RealL1 := Lp ℝ 1 circleMeasure

/-- Continuous evaluation of finite spectra before passage to L². -/
def polynomialC : Spectrum →+ C(Torus,ℂ) where
  toFun p := ⟨Laurent.eval p, Laurent.continuous_eval p⟩
  map_zero' := ContinuousMap.ext fun t => Laurent.eval_zero t
  map_add' p q := ContinuousMap.ext fun t => Laurent.eval_add p q t

/-- The actual Fourier evaluation as an L² class. -/
def polynomialL2 : Spectrum →+ Boundary :=
  (ContinuousMap.toLp 2 circleMeasure ℂ).toLinearMap.toAddMonoidHom.comp polynomialC

theorem polynomialL2_ae (p : Spectrum) : ⇑(polynomialL2 p) =ᵐ[circleMeasure] Laurent.eval p := by
  change ⇑(ContinuousMap.toLp 2 circleMeasure ℂ (polynomialC p)) =ᵐ[circleMeasure] ⇑(polynomialC p)
  exact ContinuousMap.coeFn_toLp circleMeasure (p := 2) (𝕜 := ℂ) (polynomialC p)

theorem fourierCoeff_polynomialL2 (p : Spectrum) (n : ℤ) :
    fourierCoeff (polynomialL2 p) n = (p.coeff n : ℂ) := by
  rw [fourierCoeff_congr_ae (polynomialL2_ae p), Laurent.fourierCoeff_eval]

theorem hasSum_sq_coeff (g : Boundary) :
    HasSum (fun n : ℤ => ‖fourierCoeff g n‖^2) (‖g‖^2) := by
  have h : HasSum (fun i => ‖fourierBasis.repr g i‖ ^ 2) (‖fourierBasis.repr g‖ ^ 2) := by
    apply_mod_cast lp.hasSum_norm ?_ (fourierBasis.repr g)
    simp
  simpa only [fourierBasis_repr, LinearIsometryEquiv.norm_map] using h

theorem integral_sq_eq_norm_sq (g : Boundary) : (∫ t, ‖g t‖^2 ∂haar) = ‖g‖^2 :=
  (hasSum_sq_fourierCoeff g).unique (hasSum_sq_coeff g)

theorem norm_polynomialL2_sq (p : Spectrum) :
    ‖polynomialL2 p‖^2 = (Laurent.autocorrelation p).coeff 0 := by
  rw [← integral_sq_eq_norm_sq, ← AnalyticFactor.square_integral]
  exact integral_congr_ae ((polynomialL2_ae p).mono fun _ h => congrArg (fun z : ℂ => ‖z‖^2) h)

/-- For the weights 2^(-(i+1)), the constant digit of each squared increment
alone suffices to check the summability hypothesis. -/
theorem summable_of_dyadic_energy {A : ℕ → Spectrum}
    (h : ∀ i, (Laurent.autocorrelation (A i)).coeff 0 ≤ ((1/2 : ℝ)^(i+1))^2) :
    Summable (fun i => ‖polynomialL2 (A i)‖) := by
  apply Summable.of_nonneg_of_le (fun i => norm_nonneg _) _
    ((summable_nat_add_iff 1).mpr summable_geometric_two)
  intro i
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [norm_polynomialL2_sq]
  exact h i

def partialPoly (A : ℕ → Spectrum) (N : ℕ) : Spectrum := ∑ i ∈ Finset.range N, A i

def boundary (A : ℕ → Spectrum) : Boundary := ∑' i, polynomialL2 (A i)

theorem tendsto_partial {A : ℕ → Spectrum} (hs : Summable (fun i => ‖polynomialL2 (A i)‖)) :
    Tendsto (fun N => polynomialL2 (partialPoly A N)) atTop (𝓝 (boundary A)) := by
  simpa only [partialPoly, map_sum, boundary] using hs.of_norm.hasSum.tendsto_sum_nat

private def coord (n : ℤ) : Boundary →L[ℂ] ℂ := innerSL ℂ ((@fourierBasis (1:ℝ) _) n)

private theorem coord_eq (g : Boundary) (n : ℤ) : coord n g = fourierCoeff g n := by
  rw [← fourierBasis_repr, HilbertBasis.repr_apply_apply]
  rfl

theorem hasSum_boundary_coeff {A : ℕ → Spectrum} (hs : Summable (fun i => ‖polynomialL2 (A i)‖))
    (n : ℤ) : HasSum (fun i => ((A i).coeff n : ℂ)) (fourierCoeff (boundary A) n) := by
  simpa only [coord_eq, fourierCoeff_polynomialL2, boundary] using
    (coord n).hasSum hs.of_norm.hasSum

theorem boundary_coeff_neg {A : ℕ → Spectrum} (hs : Summable (fun i => ‖polynomialL2 (A i)‖))
    (ha : ∀ i, AnalyticFactor.Analytic (A i)) {n : ℤ} (hn : n < 0) :
    fourierCoeff (boundary A) n = 0 := by
  have hz (i : ℕ) : (A i).coeff n = 0 :=
    Finsupp.notMem_support_iff.mp fun h => hn.not_ge (ha i n h)
  simpa only [hz, Complex.ofReal_zero, tsum_zero] using (hasSum_boundary_coeff hs n).tsum_eq.symm

theorem boundary_coeff_nonneg {A : ℕ → Spectrum} (hs : Summable (fun i => ‖polynomialL2 (A i)‖))
    (ha : ∀ i, Laurent.CoeffNonneg (A i)) (n : ℤ) :
    (fourierCoeff (boundary A) n).im = 0 ∧ 0 ≤ (fourierCoeff (boundary A) n).re := by
  have h := hasSum_boundary_coeff hs n
  constructor
  · simpa only [Complex.ofReal_im, tsum_zero] using (Complex.hasSum_im h).tsum_eq.symm
  · rw [← (Complex.hasSum_re h).tsum_eq]
    exact tsum_nonneg fun i => ha i n

/-- The L¹ class of the squared modulus. -/
def squareL1 (g : Boundary) : RealL1 := (innerSL ℝ (E := ℂ)).holder 1 g g

theorem squareL1_ae (g : Boundary) : ⇑(squareL1 g) =ᵐ[circleMeasure] fun t => ‖g t‖^2 := by
  unfold squareL1
  filter_upwards [(innerSL ℝ (E := ℂ)).coeFn_holder (r := 1) g g] with t ht
  exact ht.trans (real_inner_self_eq_norm_sq (g t))

theorem integrable_square (g : Boundary) : Integrable (fun t => ‖g t‖^2) haar :=
  (Lp.memLp g).integrable_norm_pow (by decide : (2:ℕ) ≠ 0)

theorem continuous_squareL1 : Continuous squareL1 :=
  ((innerSL ℝ (E := ℂ)).holderL circleMeasure 2 2 1).continuous₂.comp₂ continuous_id continuous_id

theorem tendsto_partial_square {A : ℕ → Spectrum} (hs : Summable (fun i => ‖polynomialL2 (A i)‖)) :
    Tendsto (fun N => squareL1 (polynomialL2 (partialPoly A N))) atTop (𝓝 (squareL1 (boundary A))) :=
  continuous_squareL1.continuousAt.tendsto.comp (tendsto_partial hs)

/-- The unnormalized positive measure with density |g|². -/
def squareMeasure (g : Boundary) : Measure Torus :=
  circleMeasure.withDensity (fun t => ENNReal.ofReal (‖g t‖^2))

theorem squareMeasure_univ (g : Boundary) :
    squareMeasure g univ = ENNReal.ofReal (‖g‖^2) := by
  rw [squareMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact (ofReal_integral_eq_lintegral_ofReal (integrable_square g)
    (Eventually.of_forall fun _ => sq_nonneg _)).symm.trans
      (congrArg ENNReal.ofReal (integral_sq_eq_norm_sq g))

theorem squareMeasure_polynomial (p : Spectrum) :
    squareMeasure (polynomialL2 p) = Laurent.densityMeasure (Laurent.autocorrelation p) := by
  apply withDensity_congr_ae
  filter_upwards [polynomialL2_ae p] with t ht
  simp only [ht, Laurent.eval_autocorrelation, Complex.ofReal_re]

theorem fsCoeff_squareMeasure_polynomial (p : Spectrum) (n : ℤ) :
    fsCoeff (squareMeasure (polynomialL2 p)) n = ((Laurent.autocorrelation p).coeff n : ℂ) := by
  rw [squareMeasure_polynomial, Laurent.fsCoeff_densityMeasure (Laurent.coeffEven_autocorrelation p)
    (Laurent.re_eval_autocorrelation_nonneg p)]

private def coeffL1 (n : ℤ) : RealL1 →L[ℝ] ℂ :=
  ((ContinuousLinearMap.lsmul ℝ ℝ (E := ℂ)).lpPairing circleMeasure 1 ∞).flip
    (@fourierLp (1:ℝ) _ ∞ _ (-n))

private theorem coeffL1_square (g : Boundary) (n : ℤ) :
    coeffL1 n (squareL1 g) = fsCoeff (squareMeasure g) n := by
  change (ContinuousLinearMap.lsmul ℝ ℝ (E := ℂ)).lpPairing circleMeasure 1 ∞
    (squareL1 g) (fourierLp ∞ (-n)) = _
  rw [ContinuousLinearMap.lpPairing_eq_integral]
  unfold fsCoeff squareMeasure
  have hm : AEMeasurable (fun t => ENNReal.ofReal (‖g t‖^2)) circleMeasure :=
    ENNReal.measurable_ofReal.comp_aemeasurable (integrable_square g).aemeasurable
  rw [integral_withDensity_eq_integral_toReal_smul₀ hm (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [squareL1_ae g, coeFn_fourierLp (T := (1:ℝ)) ∞ (-n)] with t ht hc
  rw [ContinuousLinearMap.lsmul_apply, ht, hc, ENNReal.toReal_ofReal (sq_nonneg _)]

/-- Each finite autocorrelation digit tends to the actual square-density Fourier coefficient. -/
theorem tendsto_autocorrelation_coeff {A : ℕ → Spectrum} (hs : Summable (fun i => ‖polynomialL2 (A i)‖))
    (n : ℤ) : Tendsto (fun N => ((Laurent.autocorrelation (partialPoly A N)).coeff n : ℂ)) atTop
      (𝓝 (fsCoeff (squareMeasure (boundary A)) n)) := by
  have h := (coeffL1 n).continuous.continuousAt.tendsto.comp (tendsto_partial_square hs)
  simpa only [Function.comp_def, coeffL1_square, fsCoeff_squareMeasure_polynomial] using h

/-- The holomorphic power series formed from the nonnegative-frequency part of g. -/
def diskFunction (g : Boundary) (z : ℂ) : ℂ := ∑' n : ℕ, fourierCoeff g (n : ℤ) * z^n

theorem coeff_norm_le (g : Boundary) (k : ℤ) : ‖fourierCoeff g k‖ ≤ ‖g‖ := by
  simpa only [fourierBasis_repr, LinearIsometryEquiv.norm_map] using
    lp.norm_apply_le_norm (by norm_num : (2:ℝ≥0∞) ≠ 0) (fourierBasis.repr g) k

theorem diskFunction_taylor (g : Boundary) :
    HasTaylorCoefficients (diskFunction g) (fun n => fourierCoeff g (n : ℤ)) := by
  intro z hz
  have hz' : ‖z‖ < 1 := by simpa only [disc, Metric.mem_ball, dist_zero_right] using hz
  apply Summable.hasSum
  apply ((summable_geometric_of_lt_one (norm_nonneg z) hz').mul_left ‖g‖).of_norm_bounded
  intro n
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right (coeff_norm_le g _) (pow_nonneg (norm_nonneg _) _)

private theorem diskFunction_differentiable (g : Boundary) : DifferentiableOn ℂ (diskFunction g) disc := by
  intro z hz
  have hz' : ‖z‖ < 1 := by simpa only [disc, Metric.mem_ball, dist_zero_right] using hz
  obtain ⟨r,hr,hr'⟩ := exists_between hz'
  have hball : DifferentiableOn ℂ (diskFunction g) (Metric.ball 0 r) := by
    apply Complex.differentiableOn_tsum_of_summable_norm
      ((summable_geometric_of_lt_one ((norm_nonneg z).trans hr.le) hr').mul_left ‖g‖)
    · intro n
      change DifferentiableOn ℂ (fun w : ℂ => fourierCoeff g (n : ℤ) * w^n) (Metric.ball 0 r)
      fun_prop
    · exact Metric.isOpen_ball
    · intro n w hw
      have hw' : ‖w‖ < r := by simpa only [Metric.mem_ball, dist_zero_right] using hw
      rw [norm_mul, norm_pow]
      exact mul_le_mul (coeff_norm_le g _) (pow_le_pow_left₀ (norm_nonneg _) hw'.le _)
        (pow_nonneg (norm_nonneg _) _) (norm_nonneg _)
  have hzball : z ∈ Metric.ball 0 r := by simpa only [Metric.mem_ball, dist_zero_right] using hr
  exact ((hball z hzball).differentiableAt (Metric.isOpen_ball.mem_nhds hzball)).differentiableWithinAt

private theorem radialCoeff_norm_le (g : Boundary) {r : ℝ} (hr : r ∈ Ico 0 1) (k : ℤ) :
    ‖radialCoeff (fun n => fourierCoeff g (n : ℤ)) r k‖ ≤ ‖fourierCoeff g k‖ := by
  cases k with
  | ofNat n =>
    change ‖fourierCoeff g (n : ℤ) * (r : ℂ)^n‖ ≤ ‖fourierCoeff g (n : ℤ)‖
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr.1]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hr.1 hr.2.le)
  | negSucc n => simpa only [radialCoeff, norm_zero] using norm_nonneg (fourierCoeff g (.negSucc n))

theorem radialSquare_le (g : Boundary) {r : ℝ} (hr : r ∈ Ico 0 1) :
    Paper.radialSquare (diskFunction g) r ≤ ‖g‖^2 := by
  have hF := diskFunction_taylor g
  have hc := continuous_radialTrace hF (fun n => coeff_norm_le g (n : ℤ)) hr
  apply hasSum_le _ (parseval_continuous hc) (hasSum_sq_coeff g)
  intro k
  rw [fourierCoeff_radialTrace hF hr]
  exact pow_le_pow_left₀ (norm_nonneg _) (radialCoeff_norm_le g hr k) 2

theorem hardyTwo_diskFunction (g : Boundary) : Paper.HardyTwo (diskFunction g) :=
  ⟨diskFunction_differentiable g, ‖g‖^2, fun _ ⟨_,hr,he⟩ => he ▸ radialSquare_le g hr⟩

private theorem radial_error_series (g : Boundary) {r : ℝ} (hr : r ∈ Ico 0 1) :
    HasSum (fun k : ℤ => ‖radialCoeff (fun n => fourierCoeff g (n : ℤ)) r k - fourierCoeff g k‖^2)
      (∫ t, ‖diskFunction g ((r : ℂ) * fourier 1 t) - g t‖^2 ∂haar) := by
  let f : C(Torus,ℂ) := ⟨_, continuous_radialTrace (diskFunction_taylor g)
    (fun n => coeff_norm_le g (n : ℤ)) hr⟩
  let v : Boundary := ContinuousMap.toLp 2 circleMeasure ℂ f
  have hv (k : ℤ) : fourierCoeff v k = radialCoeff (fun n => fourierCoeff g (n : ℤ)) r k :=
    (fourierCoeff_toLp f k).trans (congrFun (fourierCoeff_radialTrace (diskFunction_taylor g) hr) k)
  have hdiff (k : ℤ) : fourierCoeff (v-g) k =
      radialCoeff (fun n => fourierCoeff g (n : ℤ)) r k - fourierCoeff g k := by
    rw [← coord_eq, map_sub, coord_eq, coord_eq, hv]
  have he : (∫ t, ‖(v-g) t‖^2 ∂haar) = ∫ t, ‖diskFunction g ((r : ℂ)*fourier 1 t) - g t‖^2 ∂haar := by
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub v g, ContinuousMap.coeFn_toLp circleMeasure (p := 2) (𝕜 := ℂ) f] with t h₁ h₂
    change v t = f t at h₂
    rw [h₁]
    change ‖v t - g t‖^2 = ‖f t - g t‖^2
    rw [h₂]
  have h := hasSum_sq_fourierCoeff (v-g)
  change HasSum (fun k : ℤ => ‖fourierCoeff (v-g) k‖^2) (∫ t, ‖(v-g) t‖^2 ∂haar) at h
  simpa only [hdiff, he] using h

/-- Mean-square radial trace on approach to the boundary from inside the disk. -/
theorem radial_trace (g : Boundary) (hneg : ∀ k : ℤ, k < 0 → fourierCoeff g k = 0) :
    Tendsto (fun r : ℝ => ∫ t, ‖diskFunction g ((r : ℂ) * fourier 1 t) - g t‖^2 ∂haar)
      (𝓝[<] 1) (𝓝 0) := by
  let e (r : ℝ) (k : ℤ) := ‖radialCoeff (fun n => fourierCoeff g (n : ℤ)) r k - fourierCoeff g k‖^2
  have hpt (k : ℤ) : Tendsto (fun r => e r k) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    cases k with
    | ofNat n =>
      have hc : Continuous (fun r : ℝ => ‖fourierCoeff g (n : ℤ)*(r : ℂ)^n - fourierCoeff g n‖^2) := by
        fun_prop
      simpa [e, radialCoeff] using (hc.continuousAt (x := (1:ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    | negSucc n =>
      have hz := hneg (.negSucc n) (by omega)
      simp [e, radialCoeff, hz]
  have hb : ∀ᶠ r in 𝓝[<] (1 : ℝ), ∀ k, ‖e r k‖ ≤ 4*‖fourierCoeff g k‖^2 := by
    filter_upwards [Ico_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with r hr k
    have hle := (norm_sub_le (radialCoeff (fun n => fourierCoeff g (n : ℤ)) r k) (fourierCoeff g k)).trans
      (add_le_add (radialCoeff_norm_le g hr k) (le_refl ‖fourierCoeff g k‖))
    dsimp only [e]
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    calc
      _ ≤ (‖fourierCoeff g k‖ + ‖fourierCoeff g k‖)^2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
      _ = _ := by ring
  have ht := tendsto_tsum_of_dominated_convergence (f := e) (g := fun _ => (0 : ℝ))
    ((hasSum_sq_coeff g).summable.mul_left 4) hpt hb
  apply (show Tendsto (fun r => ∑' k, e r k) (𝓝[<] (1 : ℝ)) (𝓝 0) by
    simpa only [tsum_zero] using ht).congr'
  filter_upwards [Ico_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with r hr
  exact (radial_error_series g hr).tsum_eq

/-- All disk and trace assertions for the very same limit used by the square density. -/
theorem analytic_completion {A : ℕ → Spectrum} (hs : Summable (fun i => ‖polynomialL2 (A i)‖))
    (ha : ∀ i, AnalyticFactor.Analytic (A i)) (hc : ∀ i, Laurent.CoeffNonneg (A i)) :
    let g := boundary A
    let G := diskFunction g
    Paper.HardyTwo G ∧ HasTaylorCoefficients G (fun n => fourierCoeff g (n : ℤ)) ∧
      (∀ n : ℕ, (fourierCoeff g (n : ℤ)).im = 0 ∧ 0 ≤ (fourierCoeff g (n : ℤ)).re) ∧
      Tendsto (fun r : ℝ => ∫ t, ‖G ((r : ℂ)*fourier 1 t) - g t‖^2 ∂haar)
        (𝓝[<] 1) (𝓝 0) :=
  ⟨hardyTwo_diskFunction _, diskFunction_taylor _, fun n => boundary_coeff_nonneg hs hc n,
   radial_trace _ fun _ hn => boundary_coeff_neg hs ha hn⟩

end Holland.Counterexample.ACCompletion
