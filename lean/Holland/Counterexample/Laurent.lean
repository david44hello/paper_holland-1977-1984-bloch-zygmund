-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Holland.Estimates.FourierPolynomial
public import Holland.Counterexample.Lacunary
public import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic

/-! # Finite Laurent spectra on the period-one circle

The digit at an integer frequency is the real coefficient of an element of the
additive monoid algebra. Evaluation uses the positive character. Pairing with
the negative character therefore recovers the digit at the original frequency.
-/

@[expose] public noncomputable section

namespace Holland.Counterexample

open MeasureTheory
open scoped ComplexConjugate ENNReal

namespace Laurent

abbrev Poly := AddMonoidAlgebra ℝ ℤ

/-- Include a real spectrum in the complex Fourier polynomial algebra. -/
def complexify : Poly →+* Estimates.Poly :=
  AddMonoidAlgebra.mapRingHom ℤ Complex.ofRealHom

@[simp] theorem coeff_complexify (p : Poly) (k : ℤ) :
    (complexify p).coeff k = (p.coeff k : ℂ) :=
  AddMonoidAlgebra.coeff_mapRingHom Complex.ofRealHom p k

@[simp] theorem support_complexify (p : Poly) :
    (complexify p).coeff.support = p.coeff.support := by
  ext k
  simp only [Finsupp.mem_support_iff, coeff_complexify, Complex.ofReal_ne_zero]

/-- The complex evaluation homomorphism restricted to real coefficients. -/
def evalHom (t : Torus) : Poly →+* ℂ := (Estimates.evaluate t).toRingHom.comp complexify

def eval (p : Poly) (t : Torus) : ℂ := evalHom t p

theorem eval_eq_sum (p : Poly) (t : Torus) :
    eval p t = ∑ k ∈ p.coeff.support, (p.coeff k : ℂ) * fourier k t := by
  change Estimates.evaluate t (complexify p) = _
  simpa only [support_complexify, coeff_complexify] using Estimates.evaluate_sum t (complexify p)

@[simp] theorem eval_single (k : ℤ) (a : ℝ) (t : Torus) :
    eval (AddMonoidAlgebra.single k a) t = (a : ℂ) * fourier k t := by
  change Estimates.evaluate t (AddMonoidAlgebra.mapRingHom ℤ Complex.ofRealHom
    (AddMonoidAlgebra.single k a)) = _
  rw [AddMonoidAlgebra.mapRingHom_single, Estimates.evaluate, AddMonoidAlgebra.lift_single] <;> rfl

@[simp] theorem eval_zero (t : Torus) : eval 0 t = 0 := map_zero (evalHom t)

@[simp] theorem eval_add (p q : Poly) (t : Torus) :
    eval (p + q) t = eval p t + eval q t := map_add (evalHom t) p q

@[simp] theorem eval_one (t : Torus) : eval 1 t = 1 := map_one (evalHom t)

@[simp] theorem eval_mul (p q : Poly) (t : Torus) :
    eval (p * q) t = eval p t * eval q t := map_mul (evalHom t) p q

@[simp] theorem eval_pow (p : Poly) (j : ℕ) (t : Torus) :
    eval (p ^ j) t = eval p t ^ j := map_pow (evalHom t) p j

@[simp] theorem eval_sum {ι : Type*} (s : Finset ι) (f : ι → Poly) (t : Torus) :
    eval (∑ i ∈ s, f i) t = ∑ i ∈ s, eval (f i) t := map_sum (evalHom t) _ _

theorem eval_at_zero (p : Poly) :
    eval p 0 = ↑(∑ k ∈ p.coeff.support, p.coeff k) := by
  rw [eval_eq_sum]
  simp only [fourier_eval_zero, mul_one, Complex.ofReal_sum]

theorem continuous_eval (p : Poly) : Continuous (eval p) := by
  change Continuous (fun t : Torus => eval p t)
  simp_rw [eval_eq_sum]
  exact continuous_finsetSum _ fun k _ => continuous_const.mul (fourier k).continuous

theorem integral_eval_measure (p : Poly) (μ : Measure Torus) [IsFiniteMeasure μ] :
    (∫ t, eval p t ∂μ) = ∑ k ∈ p.coeff.support, (p.coeff k : ℂ) * fsCoeff μ (-k) := by
  change (∫ t, Estimates.evaluate t (complexify p) ∂μ) = _
  simpa only [support_complexify, coeff_complexify] using
    Estimates.integral_evaluate μ (complexify p)

/-- Integer convolution, summed over the finite support of its left input. -/
theorem coeff_mul (p q : Poly) (n : ℤ) :
    (p * q).coeff n = ∑ k ∈ p.coeff.support, p.coeff k * q.coeff (n - k) := by
  simpa only [Finsupp.sum, sub_eq_add_neg, add_comm] using
    AddMonoidAlgebra.coeff_mul_apply_left p q n

def CoeffNonneg (p : Poly) : Prop := ∀ k, 0 ≤ p.coeff k

theorem CoeffNonneg.mul {p q : Poly} (hp : CoeffNonneg p) (hq : CoeffNonneg q) :
    CoeffNonneg (p * q) := by
  intro n
  rw [coeff_mul]
  exact Finset.sum_nonneg fun k _ => mul_nonneg (hp k) (hq _)

def CoeffEven (p : Poly) : Prop := ∀ k, p.coeff (-k) = p.coeff k

theorem coeffEven_iff_invert_eq (p : Poly) :
    CoeffEven p ↔ LaurentPolynomial.invert p = p := by
  constructor
  · intro h
    exact LaurentPolynomial.ext fun n => (LaurentPolynomial.invert_apply p n).trans (h n)
  · intro h n
    rw [← LaurentPolynomial.invert_apply p n, h]

theorem CoeffEven.mul {p q : Poly} (hp : CoeffEven p) (hq : CoeffEven q) :
    CoeffEven (p * q) := by
  rw [coeffEven_iff_invert_eq, map_mul, (coeffEven_iff_invert_eq p).mp hp,
    (coeffEven_iff_invert_eq q).mp hq]

private theorem invert_single (k : ℤ) (a : ℝ) :
    LaurentPolynomial.invert (AddMonoidAlgebra.single k a : Poly) =
      AddMonoidAlgebra.single (-k) a :=
  AddMonoidAlgebra.domCongr_single (R := ℝ) (AddEquiv.neg ℤ) k a

theorem eval_invert (p : Poly) (t : Torus) :
    eval (LaurentPolynomial.invert p) t = conj (eval p t) := by
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => simp only [map_zero, eval_zero]
  | add p q hp hq =>
    simp only [map_add, eval_add, hp, hq]
  | single k a =>
    rw [invert_single, eval_single, eval_single, fourier_neg, map_mul, Complex.conj_ofReal]

theorem eval_neg (p : Poly) (t : Torus) : eval p (-t) = conj (eval p t) := by
  have h (k : ℤ) : fourier k (-t) = conj (fourier k t) := by
    rw [← fourier_neg]
    simp only [fourier_apply, smul_neg, neg_smul]
  simp only [eval_eq_sum, map_sum, map_mul, Complex.conj_ofReal, h]

theorem CoeffEven.eval_neg {p : Poly} (hp : CoeffEven p) (t : Torus) :
    eval p (-t) = eval p t := by
  rw [Laurent.eval_neg, ← eval_invert, (coeffEven_iff_invert_eq p).mp hp]

theorem CoeffEven.ofReal_re_eval {p : Poly} (hp : CoeffEven p) (t : Torus) :
    ((eval p t).re : ℂ) = eval p t :=
  Complex.conj_eq_iff_re.mp ((Laurent.eval_neg p t).symm.trans (hp.eval_neg t))

theorem fourierCoeff_eval (p : Poly) (n : ℤ) :
    fourierCoeff (eval p) n = (p.coeff n : ℂ) := by
  suffices h : fourierCoeff (eval p) = fun k : ℤ => (p.coeff k : ℂ) from congrFun h n
  apply fourierCoeff_eq_of_hasSum
  intro t
  have h : HasSum (fun k : ℤ => (p.coeff k : ℂ) * fourier k t) (eval p t) := by
    rw [eval_eq_sum]
    apply hasSum_sum_of_ne_finset_zero
    intro k hk
    simp only [Finsupp.notMem_support_iff.mp hk, Complex.ofReal_zero, zero_mul]
  simpa only [smul_eq_mul, mul_comm] using h

theorem integral_fourier_mul_eval (p : Poly) (n : ℤ) :
    (∫ t : Torus, fourier (-n) t * eval p t ∂haar) = (p.coeff n : ℂ) :=
  fourierCoeff_eval p n

theorem integral_eval (p : Poly) : (∫ t, eval p t ∂haar) = (p.coeff 0 : ℂ) := by
  simpa only [neg_zero, fourier_zero, one_mul] using integral_fourier_mul_eval p 0

/-- The positive measure obtained from the positive part of the real evaluation.
For a nonnegative even polynomial its density is the evaluation itself. -/
def densityMeasure (p : Poly) : Measure Torus :=
  haar.withDensity fun t => ENNReal.ofReal (eval p t).re

theorem integral_densityMeasure {p : Poly} (he : CoeffEven p)
    (hp : ∀ t, 0 ≤ (eval p t).re) (f : Torus → ℂ) :
    (∫ t, f t ∂densityMeasure p) = ∫ t, f t * eval p t ∂haar := by
  unfold densityMeasure
  calc
    _ = ∫ t, (ENNReal.ofReal (eval p t).re).toReal • f t ∂haar :=
      integral_withDensity_eq_integral_toReal_smul
        (f := fun t : Torus => ENNReal.ofReal (eval p t).re)
        (ENNReal.measurable_ofReal.comp (Complex.continuous_re.comp (continuous_eval p)).measurable)
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) f
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with t
      rw [ENNReal.toReal_ofReal (hp t)]
      calc
        _ = ((eval p t).re : ℂ) * f t := RCLike.real_smul_eq_coe_mul _ _
        _ = _ := by rw [he.ofReal_re_eval t, mul_comm]

theorem fsCoeff_densityMeasure {p : Poly} (he : CoeffEven p)
    (hp : ∀ t, 0 ≤ (eval p t).re) (n : ℤ) :
    fsCoeff (densityMeasure p) n = (p.coeff n : ℂ) :=
  (integral_densityMeasure he hp (fourier (-n))).trans (integral_fourier_mul_eval p n)

theorem integral_eval_densityMeasure {p : Poly} (he : CoeffEven p)
    (hp : ∀ t, 0 ≤ (eval p t).re) (q : Poly) :
    (∫ t, eval q t ∂densityMeasure p) = ((q * p).coeff 0 : ℂ) := by
  rw [integral_densityMeasure he hp]
  simpa only [eval_mul] using integral_eval (q * p)

theorem nonnegCoefficients_densityMeasure {p : Poly} (he : CoeffEven p)
    (hp : ∀ t, 0 ≤ (eval p t).re) (hc : CoeffNonneg p) :
    NonnegCoefficients (densityMeasure p) := by
  intro n
  rw [fsCoeff_densityMeasure he hp]
  exact ⟨rfl, hc n⟩

theorem evenMeasure_densityMeasure (p : Poly) : EvenMeasure (densityMeasure p) := by
  have hm : MeasurePreserving (fun t : Torus => -t) haar haar := by
    unfold haar
    exact Measure.measurePreserving_neg _
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply hm.measurable hs, densityMeasure,
    withDensity_apply _ (hm.measurable hs), withDensity_apply _ hs]
  simpa only [eval_neg, Complex.conj_re] using
    hm.setLIntegral_comp_preimage_emb measurableEmbedding_neg
      (fun t => ENNReal.ofReal (eval p t).re) s

theorem densityMeasure_univ {p : Poly} (hp : ∀ t, 0 ≤ (eval p t).re) :
    densityMeasure p Set.univ = ENNReal.ofReal (p.coeff 0) := by
  have hi : Integrable (eval p) haar := by
    unfold haar
    exact Estimates.integrable_evaluate _ (complexify p)
  have hr : (∫ t, (eval p t).re ∂haar) = p.coeff 0 :=
    (integral_re hi).trans (congrArg Complex.re (integral_eval p))
  rw [densityMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact (ofReal_integral_eq_lintegral_ofReal (f := fun t => (eval p t).re)
    hi.re (Filter.Eventually.of_forall hp)).symm.trans (congrArg ENNReal.ofReal hr)

theorem isProbabilityMeasure_densityMeasure {p : Poly} (hp : ∀ t, 0 ≤ (eval p t).re)
    (h0 : p.coeff 0 = 1) : IsProbabilityMeasure (densityMeasure p) :=
  ⟨by rw [densityMeasure_univ hp, h0, ENNReal.ofReal_one]⟩

/-- Autocorrelation in the coefficient ring. -/
def autocorrelation (a : Poly) : Poly := a * LaurentPolynomial.invert a

theorem coeff_autocorrelation (a : Poly) (n : ℤ) :
    (autocorrelation a).coeff n =
      ∑ k ∈ a.coeff.support, a.coeff k * a.coeff (k - n) := by
  simp only [autocorrelation, coeff_mul, LaurentPolynomial.invert_apply, neg_sub]

theorem coeff_zero_autocorrelation (a : Poly) :
    (autocorrelation a).coeff 0 = ∑ k ∈ a.coeff.support, a.coeff k ^ 2 := by
  simp only [coeff_autocorrelation, sub_zero, pow_two]

theorem coeffEven_autocorrelation (a : Poly) : CoeffEven (autocorrelation a) := by
  rw [coeffEven_iff_invert_eq, autocorrelation, map_mul, LaurentPolynomial.involutive_invert a,
    mul_comm]

theorem eval_autocorrelation (a : Poly) (t : Torus) :
    eval (autocorrelation a) t = ((‖eval a t‖ ^ 2 : ℝ) : ℂ) := by
  rw [autocorrelation, eval_mul, eval_invert, Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem re_eval_autocorrelation_nonneg (a : Poly) (t : Torus) :
    0 ≤ (eval (autocorrelation a) t).re := by
  rw [eval_autocorrelation, Complex.ofReal_re]
  exact sq_nonneg _

end Laurent

/-- The analytic polynomial with frequencies 16, 256, … and harmonic weights. -/
def lacunaryAnalytic (R : ℕ) : Laurent.Poly :=
  ∑ j ∈ Finset.range R, AddMonoidAlgebra.single (frequency j : ℤ) (amplitude R j)

/-- The Laurent polynomial representing the paper's square Q_R. -/
def lacunarySquare (R : ℕ) : Laurent.Poly := Laurent.autocorrelation (lacunaryAnalytic R)

theorem eval_lacunaryAnalytic (R : ℕ) (t : Torus) :
    Laurent.eval (lacunaryAnalytic R) t =
      ∑ j ∈ Finset.range R, (amplitude R j : ℂ) * fourier (frequency j : ℤ) t := by
  simp only [lacunaryAnalytic, Laurent.eval_sum, Laurent.eval_single]

theorem eval_lacunarySquare (R : ℕ) (t : Torus) :
    Laurent.eval (lacunarySquare R) t =
      ((‖∑ j ∈ Finset.range R, (amplitude R j : ℂ) * fourier (frequency j : ℤ) t‖ ^ 2 : ℝ) : ℂ) := by
  rw [lacunarySquare, Laurent.eval_autocorrelation, eval_lacunaryAnalytic]

theorem coeffEven_lacunarySquare (R : ℕ) : Laurent.CoeffEven (lacunarySquare R) :=
  Laurent.coeffEven_autocorrelation _

theorem re_eval_lacunarySquare_nonneg (R : ℕ) (t : Torus) :
    0 ≤ (Laurent.eval (lacunarySquare R) t).re :=
  Laurent.re_eval_autocorrelation_nonneg _ _

/-- Each ordered pair contributes its weight at its signed frequency difference. -/
theorem lacunarySquare_eq_sum (R : ℕ) :
    lacunarySquare R = ∑ j ∈ Finset.range R, ∑ i ∈ Finset.range R,
      AddMonoidAlgebra.single ((frequency j : ℤ) - frequency i)
        (amplitude R j * amplitude R i) := by
  unfold lacunarySquare Laurent.autocorrelation lacunaryAnalytic
  rw [Finset.sum_mul]
  simp only [map_sum, Laurent.invert_single, Finset.mul_sum,
    AddMonoidAlgebra.single_mul_single, sub_eq_add_neg]

theorem coeff_lacunarySquare (R : ℕ) (n : ℤ) :
    (lacunarySquare R).coeff n = ∑ j ∈ Finset.range R, ∑ i ∈ Finset.range R,
      if (frequency j : ℤ) - frequency i = n then amplitude R j * amplitude R i else 0 := by
  rw [lacunarySquare_eq_sum]
  simp only [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

theorem coeffNonneg_lacunarySquare (R : ℕ) : Laurent.CoeffNonneg (lacunarySquare R) := by
  intro n
  rw [coeff_lacunarySquare]
  refine Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => ?_
  split_ifs
  · unfold amplitude
    positivity
  · exact le_rfl

theorem coeff_zero_lacunarySquare {R : ℕ} (hR : 0 < R) :
    (lacunarySquare R).coeff 0 = 1 := by
  rw [coeff_lacunarySquare, ← amplitude_sq_sum hR]
  apply Finset.sum_congr rfl
  intro j hj
  have hd (i : ℕ) : (frequency j : ℤ) - frequency i = 0 ↔ i = j := by
    rw [sub_eq_zero, Nat.cast_inj, frequency_strictMono.injective.eq_iff]
    exact eq_comm
  simp only [hd, Finset.sum_ite_eq', hj, ite_true, pow_two]

/-- A positive lag occurs for exactly one ordered pair. -/
theorem coeff_lacunarySquare_lag {R i j : ℕ} (hij : i < j) (hj : j < R) :
    (lacunarySquare R).coeff ((frequency j : ℤ) - frequency i) =
      amplitude R j * amplitude R i := by
  have hfreq := frequency_strictMono hij
  have hpair (b a : ℕ) :
      (frequency b : ℤ) - frequency a = (frequency j : ℤ) - frequency i ↔ b = j ∧ a = i := by
    constructor
    · intro h
      have hab := frequency_strictMono.lt_iff_lt.mp (show frequency a < frequency b by omega)
      obtain ⟨ha, hb⟩ := lag_injective hab hij (by omega)
      exact ⟨hb, ha⟩
    · rintro ⟨rfl, rfl⟩
      rfl
  rw [coeff_lacunarySquare, Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr hj)]
  · simp [hpair, hij.trans hj]
  · intro b _ hb
    exact Finset.sum_eq_zero fun a _ => by simp [hpair, hb]

theorem fsCoeff_lacunarySquare (R : ℕ) (n : ℤ) :
    fsCoeff (Laurent.densityMeasure (lacunarySquare R)) n = ((lacunarySquare R).coeff n : ℂ) :=
  Laurent.fsCoeff_densityMeasure (coeffEven_lacunarySquare R) (re_eval_lacunarySquare_nonneg R) n

theorem isProbabilityMeasure_lacunarySquare {R : ℕ} (hR : 0 < R) :
    IsProbabilityMeasure (Laurent.densityMeasure (lacunarySquare R)) :=
  Laurent.isProbabilityMeasure_densityMeasure (re_eval_lacunarySquare_nonneg R)
    (coeff_zero_lacunarySquare hR)

end Holland.Counterexample
