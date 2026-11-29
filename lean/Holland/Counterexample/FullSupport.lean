-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Holland.Counterexample.FourierLimit
public import Holland.Counterexample.BlockLimit
public import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

/-! # Full support of the concrete lacunary product -/

@[expose] public noncomputable section

namespace Holland.Counterexample.Construction

open MeasureTheory Filter Set
open scoped Topology ENNReal

private abbrev rad (i : ℕ) : ℤ := |L i| * (frequency (R i) : ℤ)

theorem tailSeparation (t : ℕ) :
    StageMoments.Separation (fun i ↦ q (t+i)) (fun i ↦ L (t+i))
      (fun i ↦ |L (t+i)| * (frequency (R (t+i)) : ℤ)) := by
  refine ⟨fun i ↦ separation.radius_nonneg (t+i), fun i ↦ separation.within (t+i), ?_⟩
  intro i
  have h := separation.gap (t+i)
  change 3 * (∑ j ∈ Finset.range (t+i), rad j) < L (t+i) at h
  rw [Finset.sum_range_add] at h
  have hp := Finset.sum_nonneg (s := Finset.range t) (fun j _ ↦ separation.radius_nonneg j)
  change 0 ≤ ∑ j ∈ Finset.range t, rad j at hp
  change 3 * (∑ j ∈ Finset.range i, rad (t+j)) < L (t+i)
  linarith

theorem tailFactors (t : ℕ) : StageMoments.DensityFactors (fun i ↦ q (t+i)) :=
  ⟨fun i ↦ factors.even (t+i), fun i ↦ factors.nonneg (t+i), fun i ↦ factors.normalized (t+i)⟩

def tailPolynomial (t n : ℕ) : Spectrum :=
  StageMoments.stageProduct (fun i ↦ q (t+i)) (fun i ↦ L (t+i)) n

def tailProbability (t : ℕ) : ℕ → ProbabilityMeasure Torus :=
  StageMoments.probability (tailSeparation t) (tailFactors t)

def tailMeasure (t : ℕ) : ProbabilityMeasure Torus := weakLimit (tailProbability t)

theorem density_mul_tail (t n : ℕ) : density (t+n) = density t * tailPolynomial t n := by
  simp only [density_eq_product, tailPolynomial, StageMoments.stageProduct, Finset.prod_range_add]

private theorem tendsto_tail (t : ℕ) :
    Tendsto (tailProbability t) (tailU : Filter ℕ) (𝓝 (tailMeasure t)) := by
  simpa only [Tendsto, ← Ultrafilter.coe_map, tailMeasure, weakLimit] using
    (Ultrafilter.map (tailProbability t) tailU).le_nhds_lim

private theorem measuredTest {P : ℕ → ProbabilityMeasure Torus} {m : ProbabilityMeasure Torus}
    {l : Filter ℕ} (h : Tendsto P l (𝓝 m)) (f : C(Torus, ℝ)) :
    Tendsto (fun n ↦ ∫ x, f x ∂(P n : Measure Torus)) l (𝓝 (∫ x, f x ∂(m : Measure Torus))) :=
  (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℝ).mp h
    (BoundedContinuousFunction.mkOfCompact f)

private def headValue (t : ℕ) (x : Torus) := (Laurent.eval (density t) x).re

private theorem head_cont (t : ℕ) : Continuous (headValue t) :=
  Complex.continuous_re.comp (Laurent.continuous_eval _)

private theorem head_nonneg (t : ℕ) (x : Torus) : 0 ≤ headValue t x := by
  simpa only [headValue, density_eq_product] using StageMoments.nonneg_stageProduct factors L t x

private theorem stage_split (t n : ℕ) :
    (StageMoments.probability separation factors (t+n) : Measure Torus) =
      (tailProbability t n : Measure Torus).withDensity (fun x ↦ ENNReal.ofReal (headValue t x)) := by
  change Laurent.densityMeasure (StageMoments.stageProduct q L (t+n)) =
    (Laurent.densityMeasure (tailPolynomial t n)).withDensity _
  rw [← density_eq_product, density_mul_tail]
  unfold Laurent.densityMeasure
  have h₁ : Measurable (fun x ↦ ENNReal.ofReal (Laurent.eval (tailPolynomial t n) x).re) :=
    ENNReal.measurable_ofReal.comp (Complex.continuous_re.comp (Laurent.continuous_eval _)).measurable
  have h₂ : Measurable (fun x ↦ ENNReal.ofReal (headValue t x)) :=
    ENNReal.measurable_ofReal.comp (head_cont t).measurable
  rw [← withDensity_mul haar h₁ h₂]
  congr 1
  funext x
  have he : Laurent.CoeffEven (density t) := by
    rw [density_eq_product]
    exact StageMoments.even_stageProduct factors L t
  have him := congrArg Complex.im (he.ofReal_re_eval x)
  simp only [Complex.ofReal_im] at him
  rw [Laurent.eval_mul, Complex.mul_re, ← him, zero_mul, sub_zero]
  change ENNReal.ofReal (headValue t x * _) = _ * ENNReal.ofReal (headValue t x)
  rw [ENNReal.ofReal_mul (head_nonneg t x), mul_comm]

private theorem integral_head (t : ℕ) (ν : Measure Torus) (f : Torus → ℝ) :
    (∫ x, f x ∂ν.withDensity (fun y ↦ ENNReal.ofReal (headValue t y))) =
      ∫ x, headValue t x * f x ∂ν := by
  have hw : Measurable (fun x ↦ ENNReal.ofReal (headValue t x)) :=
    ENNReal.measurable_ofReal.comp (head_cont t).measurable
  rw [integral_withDensity_eq_integral_toReal_smul hw (ae_of_all ν fun _ ↦ ENNReal.ofReal_lt_top) f]
  simp only [ENNReal.toReal_ofReal (head_nonneg t _), smul_eq_mul]

/-- Removing a finite prefix yields a tail law whose weighting by that
same prefix recovers the original witness. -/
theorem measure_eq_head_withDensity_tail (t : ℕ) :
    (μ : Measure Torus) = (tailMeasure t : Measure Torus).withDensity
      (fun x ↦ ENNReal.ofReal (Laurent.eval (density t) x).re) := by
  let ν := (tailMeasure t : Measure Torus)
  change (μ : Measure Torus) = ν.withDensity (fun x ↦ ENNReal.ofReal (headValue t x))
  letI : IsFiniteMeasure (ν.withDensity (fun x ↦ ENNReal.ofReal (headValue t x))) :=
    isFiniteMeasure_withDensity_ofReal
      (((head_cont t).integrable_of_hasCompactSupport (μ := ν) (.of_compactSpace _)).2)
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [integral_head]
  have ht : Tendsto (fun n : ℕ ↦ t+n) (tailU : Filter ℕ) atTop :=
    (by simpa only [add_comm t] using (tendsto_add_atTop_nat t) :
      Tendsto (fun n : ℕ ↦ t+n) atTop atTop).mono_left (Ultrafilter.of_le _)
  have hg := measuredTest (tendsto_probabilities.comp ht) f.toContinuousMap
  let b : C(Torus, ℝ) := ⟨fun x ↦ headValue t x * f x, (head_cont t).mul f.continuous⟩
  have hb := measuredTest (tendsto_tail t) b
  apply tendsto_nhds_unique hg
  apply hb.congr
  intro n
  change (∫ x, headValue t x * f x ∂(tailProbability t n : Measure Torus)) =
    ∫ x, f x ∂(StageMoments.probability separation factors (t+n) : Measure Torus)
  rw [stage_split, integral_head]

theorem dilation_dvd {t n : ℕ} (h : t ≤ n) : L t ∣ L n := by
  have he : ell t ≤ ell n := Nat.add_le_add_right (radius_strictMono.monotone h) 4
  exact pow_dvd_pow (2 : ℤ) he

private theorem tail_period (t n : ℕ) {h : Torus} (hh : L t • h = 0) (x : Torus) :
    Laurent.eval (tailPolynomial t n) (h+x) = Laurent.eval (tailPolynomial t n) x := by
  have hp (i : ℕ) : L (t+i) • h = 0 := by
    obtain ⟨m, hm⟩ := dilation_dvd (Nat.le_add_right t i)
    rw [hm, mul_comm, mul_smul, hh, smul_zero]
  change Laurent.evalHom (h+x) (∏ i ∈ Finset.range n, dilate (L (t+i)) (q (t+i))) =
    Laurent.evalHom x (∏ i ∈ Finset.range n, dilate (L (t+i)) (q (t+i)))
  rw [map_prod, map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  change Laurent.eval _ (h+x) = Laurent.eval _ x
  rw [StageMoments.eval_dilate, StageMoments.eval_dilate, smul_add, hp, zero_add]

/-- All translations killed by the next dilation preserve the tail law. -/
theorem tailMeasure_map_add (t : ℕ) {h : Torus} (hh : L t • h = 0) :
    Measure.map (h + ·) (tailMeasure t : Measure Torus) = (tailMeasure t : Measure Torus) := by
  let rot (m : ProbabilityMeasure Torus) := m.map (h + ·)
  have hrot : Continuous rot := ProbabilityMeasure.continuous_map (continuous_const.add continuous_id)
  have hfinite (n : ℕ) : rot (tailProbability t n) = tailProbability t n := by
    apply Subtype.ext
    change Measure.map (h + ·) (Laurent.densityMeasure (tailPolynomial t n)) = _
    have hp : MeasurePreserving (h + ·) haar haar := by
      unfold haar
      exact measurePreserving_add_left _ _
    ext s hs
    change (Measure.map (h + ·) (Laurent.densityMeasure (tailPolynomial t n))) s =
      Laurent.densityMeasure (tailPolynomial t n) s
    rw [Measure.map_apply hp.measurable hs, Laurent.densityMeasure, withDensity_apply _ (hp.measurable hs),
      withDensity_apply _ hs]
    simpa only [Function.comp_apply, tail_period t n hh] using hp.setLIntegral_comp_preimage hs
      (ENNReal.measurable_ofReal.comp (Complex.continuous_re.comp (Laurent.continuous_eval (tailPolynomial t n))).measurable)
  have he : rot (tailMeasure t) = tailMeasure t :=
    tendsto_nhds_unique ((hrot.tendsto _).comp (tendsto_tail t)) ((tendsto_tail t).congr fun n ↦ (hfinite n).symm)
  exact congrArg (fun m : ProbabilityMeasure Torus ↦ (m : Measure Torus)) he

private theorem fourier_nat (n : ℕ) (x : Torus) : fourier (n : ℤ) x = fourier 1 x ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, fourier_add, ih, pow_succ]

private def headPolynomial (t : ℕ) : Polynomial ℂ :=
  ∑ k ∈ (density t).coeff.support,
    Polynomial.monomial (k + (radius t : ℤ)).toNat ((density t).coeff k : ℂ)

private theorem eval_headPolynomial (t : ℕ) (x : Torus) :
    (headPolynomial t).eval (fourier 1 x) = fourier (radius t : ℤ) x * Laurent.eval (density t) x := by
  simp only [headPolynomial, Polynomial.eval_finsetSum, Polynomial.eval_monomial,
    Laurent.eval_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have h := (abs_le.mp (within_density t k hk)).1
  rw [← fourier_nat, Int.toNat_of_nonneg (by omega : 0 ≤ k + (radius t : ℤ)), fourier_add]
  ring

private theorem finite_head_zeros (t : ℕ) : {x | ENNReal.ofReal (headValue t x) = 0}.Finite := by
  have he : Laurent.CoeffEven (density t) := by
    rw [density_eq_product]
    exact StageMoments.even_stageProduct factors L t
  have hc : (density t).coeff 0 = 1 := by
    rw [density_eq_product, StageMoments.coeff_zero_stageProduct separation factors.normalized]
  have hsum := Finset.single_le_sum (s := (density t).coeff.support)
    (fun k _ ↦ coeff_nonneg_density t k) (Finsupp.mem_support_iff.mpr (hc.trans_ne one_ne_zero))
  have hn : headPolynomial t ≠ 0 := by
    intro hz
    have h := eval_headPolynomial t 0
    rw [hz, Polynomial.eval_zero, fourier_eval_zero, one_mul, Laurent.eval_at_zero] at h
    have hz' := congrArg Complex.re h
    simp only [Complex.zero_re, Complex.ofReal_re] at hz'
    linarith
  have hi : Function.Injective (fun x : Torus ↦ fourier 1 x) := by
    intro x y h
    simp only [fourier_one, Circle.coe_inj] at h
    exact AddCircle.injective_toCircle one_ne_zero h
  refine ((Polynomial.finite_setOfPred_isRoot hn).preimage hi.injOn).subset ?_
  intro x hx
  have hr : headValue t x = 0 := le_antisymm (ENNReal.ofReal_eq_zero.mp hx) (head_nonneg t x)
  have hz : Laurent.eval (density t) x = 0 := (he.ofReal_re_eval x).symm.trans (by
    change ((headValue t x : ℝ) : ℂ) = 0
    rw [hr, Complex.ofReal_zero])
  change (headPolynomial t).eval (fourier 1 x) = 0
  rw [eval_headPolynomial, hz, mul_zero]

/-- Translation by a period of the tail preserves the null sets of the
witness. The head can vanish only at finitely many points, which the
concrete witness and its translates give measure zero. -/
theorem map_add_absolutelyContinuous (t : ℕ) {h : Torus} (hh : L t • h = 0) :
    Measure.map (h + ·) (μ : Measure Torus) ≪ (μ : Measure Torus) := by
  let m := (μ : Measure Torus)
  let ν := (tailMeasure t : Measure Torus)
  let w (x : Torus) := ENNReal.ofReal (headValue t x)
  have hm : m = ν.withDensity w := measure_eq_head_withDensity_tail t
  have hac : m ≪ ν := by rw [hm]; exact withDensity_absolutelyContinuous ν w
  have hw : Measurable w := ENNReal.measurable_ofReal.comp (head_cont t).measurable
  let e := Homeomorph.addLeft h
  have he : MeasurableEmbedding e := e.toMeasurableEquiv.measurableEmbedding
  have hν : Measure.map e ν = ν := tailMeasure_map_add t hh
  letI : NullSingletonClass m := nullSingleton_measure
  apply Measure.AbsolutelyContinuous.mk
  intro s hs hms
  change (Measure.map e m) s = 0
  rw [he.map_apply]
  have hm0 : m s = 0 := hms
  rw [hm] at hm0
  have hms' : ν ({x | w x ≠ 0} ∩ s) = 0 := (withDensity_apply_eq_zero hw).mp hm0
  have hclean : m (e ⁻¹' ({x | w x ≠ 0} ∩ s)) = 0 := hac (by
    rw [← he.map_apply, hν]
    exact hms')
  have hbad : m (e ⁻¹' {x | w x = 0}) = 0 :=
    ((finite_head_zeros t).preimage e.injective.injOn).measure_zero m
  refine measure_mono_null (t := (e ⁻¹' ({x | w x ≠ 0} ∩ s)) ∪ (e ⁻¹' {x | w x = 0})) ?_
    (measure_union_null hclean hbad)
  intro x hx
  by_cases hz : w (e x) = 0
  · exact Or.inr hz
  · exact Or.inl ⟨hz, hx⟩

private theorem period_mono {t n : ℕ} (htn : t ≤ n) {h : Torus} (hh : L t • h = 0) :
    L n • h = 0 := by
  obtain ⟨m, hm⟩ := dilation_dvd htn
  rw [hm, mul_comm, mul_smul, hh, smul_zero]

/-- The union of the nested finite rotation groups of the tails. -/
def tailPeriods : AddSubgroup Torus where
  carrier := {h | ∃ t, L t • h = 0}
  zero_mem' := ⟨0, smul_zero _⟩
  add_mem' := by
    rintro a b ⟨t, ht⟩ ⟨n, hn⟩
    exact ⟨max t n, by rw [smul_add, period_mono (le_max_left t n) ht,
      period_mono (le_max_right t n) hn, zero_add]⟩
  neg_mem' := by
    rintro a ⟨t, ht⟩
    exact ⟨t, by rw [smul_neg, ht, neg_zero]⟩

theorem dense_tailPeriods : Dense (tailPeriods : Set Torus) := by
  apply AddCircle.dense_addSubgroup_iff_ne_zmultiples.mpr
  intro a ha he
  let t := addOrderOf a
  let N : ℕ := 2 ^ ell t
  let z : Torus := ((1 / (N : ℝ) : ℝ) : Torus)
  have hN : 0 < N := pow_pos (by decide) _
  have ho : addOrderOf z = N := AddCircle.addOrderOf_period_div hN
  have hL : L t = (N : ℤ) := by simp [L, N]
  have hper : z ∈ tailPeriods := ⟨t, by rw [hL, natCast_zsmul, ← ho, addOrderOf_nsmul_eq_zero]⟩
  rw [he] at hper
  have hd := Nat.le_of_dvd (Nat.pos_of_ne_zero ha) (addOrderOf_dvd_of_mem_zmultiples hper)
  rw [ho] at hd
  have ht : t ≤ ell t := by
    change t ≤ radius t + 4
    exact (show t ≤ radius t from radius_strictMono.id_le t).trans (Nat.le_add_right _ _)
  exact (ht.trans_lt (show ell t < N from Nat.lt_two_pow_self)).not_ge hd

theorem support_measure : (μ : Measure Torus).support = univ := by
  let m := (μ : Measure Torus)
  obtain ⟨x, hx⟩ := Measure.nonempty_support (μ := m) (by
    intro he
    have h : m univ = 1 := measure_univ
    rw [he] at h
    simp at h)
  have hperiod (h : Torus) (hh : h ∈ tailPeriods) : h + x ∈ m.support := by
    obtain ⟨t, ht⟩ := hh
    apply (map_add_absolutelyContinuous t ht).support_mono
    apply (Measure.mem_support_iff_forall _).mpr
    intro U hU
    let e := Homeomorph.addLeft h
    change Measure.map e m U > 0
    have he : MeasurableEmbedding (fun x ↦ e x) := e.toMeasurableEquiv.measurableEmbedding
    rw [he.map_apply]
    exact (Measure.mem_support_iff_forall x).mp hx _ (e.continuous.continuousAt.preimage_mem_nhds hU)
  have hclosed : IsClosed {h : Torus | h + x ∈ m.support} :=
    m.isClosed_support.preimage (continuous_id.add continuous_const)
  apply Set.eq_univ_of_forall
  intro y
  have hy : (y-x) + x ∈ m.support :=
    dense_tailPeriods.induction (P := fun h : Torus ↦ h + x ∈ m.support) hperiod hclosed (y-x)
  simpa only [sub_add_cancel] using hy

end Holland.Counterexample.Construction
