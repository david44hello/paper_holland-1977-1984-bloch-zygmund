-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Holland.Counterexample.BlockLimit
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic

/-! # The primitive of the stabilized measure

Pairing the two signs of each finite Fourier digit gives a cosine. Integrating
on the closed arc gives a sine divided by its radian frequency. The limit
measure has null endpoints, so the same arc masses converge along the
ultrafilter defining the measure.
-/

@[expose] public noncomputable section

namespace Holland.Counterexample

open MeasureTheory Filter Set
open scoped Topology Real

/-- The summand at the positive frequency j+1, before the common factor 1/π. -/
def primitiveSineTerm (ν : Measure Torus) (θ : ℝ) (j : ℕ) : ℝ :=
  (fsCoeff ν ((j : ℤ)+1)).re / ((j : ℝ)+1) * Real.sin (((j : ℝ)+1)*θ)

theorem summable_norm_fsCoeff_div_nat (ν : Measure Torus) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ k, blockSum ν k ≤ C) :
    Summable (fun n : ℕ => ‖fsCoeff ν (n : ℤ)‖ / (n : ℝ)) := by
  let f (n : ℕ) := ‖fsCoeff ν (n : ℤ)‖ / (n : ℝ)
  have hf (n : ℕ) : 0 ≤ f n := div_nonneg (norm_nonneg _) (Nat.cast_nonneg _)
  have hblock (k : ℕ) : ∑ n ∈ dyadicBlock k, f n ≤ C/(2:ℝ)^k := by
    calc
      _ ≤ ∑ n ∈ dyadicBlock k, ‖fsCoeff ν (n : ℤ)‖ / (2:ℝ)^k := by
        refine Finset.sum_le_sum fun n hn => ?_
        exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
          (by exact_mod_cast (Finset.mem_Ico.mp hn).1)
      _ = blockSum ν k / (2:ℝ)^k := by rw [blockSum, Finset.sum_div]
      _ ≤ _ := div_le_div_of_nonneg_right (hb k) (by positivity)
  have hpartial (k : ℕ) : ∑ n ∈ Finset.range (2^k), f n ≤ 2*C - 2*C/(2:ℝ)^k := by
    induction k with
    | zero => simp [f]
    | succ k ih =>
      have hn : (2:ℕ)^k ≤ 2^(k+1) := by rw [pow_succ]; omega
      rw [← Finset.sum_range_add_sum_Ico f hn]
      calc
        _ ≤ (2*C - 2*C/(2:ℝ)^k) + C/(2:ℝ)^k := add_le_add ih (hblock k)
        _ = _ := by rw [pow_succ]; field_simp <;> ring
  apply summable_of_sum_range_le (c := 2*C) hf
  intro N
  calc
    _ ≤ ∑ n ∈ Finset.range (2^N), f n :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono Nat.lt_two_pow_self.le)
        fun n _ _ => hf n
    _ ≤ _ := (hpartial N).trans (sub_le_self _ (by positivity))

theorem summable_primitiveSineTerm (ν : Measure Torus) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ k, blockSum ν k ≤ C) (θ : ℝ) : Summable (primitiveSineTerm ν θ) := by
  have h := (summable_nat_add_iff 1).mpr (summable_norm_fsCoeff_div_nat ν hC hb)
  apply h.of_norm_bounded
  intro j
  simp only [primitiveSineTerm, Nat.cast_add, Nat.cast_one, Real.norm_eq_abs, abs_mul, abs_div,
    abs_of_nonneg (show 0 ≤ (j:ℝ)+1 by positivity)]
  have hdiv := div_le_div_of_nonneg_right (Complex.abs_re_le_norm (fsCoeff ν ((j:ℤ)+1)))
    (show 0 ≤ (j:ℝ)+1 by positivity)
  calc
    _ ≤ |(fsCoeff ν ((j:ℤ)+1)).re| / ((j:ℝ)+1) * 1 :=
      mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by positivity)
    _ ≤ _ := by simpa only [mul_one] using hdiv

def primitiveArc (u : ℝ) : Set Torus := ((↑) : ℝ → Torus) '' Icc 0 u

private theorem arc_closed (u : ℝ) : IsClosed (primitiveArc u) :=
  (isCompact_Icc.image (AddCircle.continuous_mk' 1)).isClosed

private theorem arc_null_frontier (ν : Measure Torus) [NullSingletonClass ν] (u : ℝ) :
    ν (frontier (primitiveArc u)) = 0 := by
  have hopen : IsOpen (((↑) : ℝ → Torus) '' Ioo 0 u) :=
    QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
  have hsub : ((↑) : ℝ → Torus) '' Ioo 0 u ⊆ interior (primitiveArc u) :=
    hopen.subset_interior_iff.mpr (image_mono Ioo_subset_Icc_self)
  have hnull := ((Set.finite_singleton (u : Torus)).insert (0 : Torus)).measure_zero ν
  refine measure_mono_null ?_ hnull
  intro y hy
  rw [frontier, (arc_closed u).closure_eq] at hy
  obtain ⟨v,hv,rfl⟩ := hy.1
  rcases eq_or_lt_of_le hv.1 with h | h
  · subst v
    simp
  rcases eq_or_lt_of_le hv.2 with h' | h'
  · subst v
    simp
  exact (hy.2 (hsub ⟨v,⟨h,h'⟩,rfl⟩)).elim

/-- Integration over the unwrapped arc for the unit-period Haar measure. -/
private theorem integral_arc (f : Torus → ℝ) (hf : Continuous f) {u : ℝ}
    (hu : 0 ≤ u) (hu' : u < 1) :
    (∫ y in primitiveArc u, f y ∂haar) = ∫ x in (0:ℝ)..u, f (x : Torus) := by
  let a := (u-1)/2
  have hsub : Icc 0 u ⊆ Ioc a (a+1) := by
    intro x hx
    exact ⟨by dsimp [a]; linarith [hx.1], by dsimp [a]; linarith [hx.2]⟩
  have hi : InjOn ((↑) : ℝ → Torus) (Ioc a (a+1)) := fun x hx y hy he =>
    (AddCircle.coe_eq_coe_iff_of_mem_Ioc hx hy).mp he
  have hm := UnitAddCircle.measurePreserving_mk a
  have hhaar : haar = (volume : Measure Torus) := by
    simpa [haar] using (AddCircle.volume_eq_smul_haarAddCircle (T := (1:ℝ))).symm
  rw [hhaar, ← hm.map_eq, setIntegral_map (arc_closed u).measurableSet hf.aestronglyMeasurable
    hm.aemeasurable, Measure.restrict_restrict (hm.measurable (arc_closed u).measurableSet)]
  rw [show ((↑) : ℝ → Torus) ⁻¹' primitiveArc u ∩ Ioc a (a+1) = Icc 0 u from
    hi.preimage_image_inter hsub, integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hu]

private theorem fourier_re_coe (n : ℤ) (x : ℝ) :
    (fourier n (x : Torus)).re = Real.cos (2*π*(n:ℝ)*x) := by
  rw [fourier_coe_apply, ← Complex.exp_ofReal_mul_I_re]
  congr 2
  push_cast
  ring

private theorem eval_re_cos (p : Spectrum) {D : ℕ} (hw : Within p (D:ℤ))
    (he : Laurent.CoeffEven p) (x : ℝ) :
    (Laurent.eval p (x : Torus)).re = p.coeff 0 +
      ∑ j ∈ Finset.range D, 2 * p.coeff ((j:ℤ)+1) * Real.cos (2*π*((j:ℝ)+1)*x) := by
  let f (n : ℤ) := p.coeff n * (fourier n (x : Torus)).re
  have hall : HasSum f (Laurent.eval p (x : Torus)).re := by
    rw [Laurent.eval_eq_sum, Complex.re_sum]
    simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] using
      (hasSum_sum_of_ne_finset_zero (s := p.coeff.support) (f := f) fun n hn => by
        simp [f,Finsupp.notMem_support_iff.mp hn])
  let A := ∑ j ∈ Finset.range D, f ((j:ℤ)+1)
  have hp : HasSum (fun j : ℕ => f ((j:ℤ)+1)) A := by
    apply hasSum_sum_of_ne_finset_zero
    intro j hj
    have hD : D ≤ j := Nat.le_of_not_gt (fun hj' => hj (Finset.mem_range.mpr hj'))
    have hpos : 0 ≤ (j:ℤ)+1 := by omega
    have hcut : (D:ℤ) < |(j:ℤ)+1| := by rw [abs_of_nonneg hpos]; omega
    simp only [f, within_coeff_eq_zero hw hcut, zero_mul]
  have hn (n : ℤ) : f (-n) = f n := by simp only [f, he n, fourier_neg, Complex.conj_re]
  have hp' : HasSum (fun j : ℕ => f (-((j:ℤ)+1))) A := by simpa only [hn] using hp
  rw [hall.unique (HasSum.of_add_one_of_neg_add_one hp hp')]
  have h0 : f 0 = p.coeff 0 := by simp only [f, fourier_zero, Complex.one_re, mul_one]
  rw [h0, show A + p.coeff 0 + A = p.coeff 0 + 2*A by ring]
  dsimp only [A]
  rw [Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  simp only [f, fourier_re_coe, Int.cast_add, Int.cast_natCast, Int.cast_one]
  ring

private theorem sin_periodFraction (n : ℕ) (θ : ℝ) :
    Real.sin (2*π*(n:ℝ)*periodFraction θ) = Real.sin ((n:ℝ)*θ) := by
  let m : ℤ := ⌊θ/(2*π)⌋
  have hfrac : periodFraction θ = θ/(2*π) - (m : ℝ) := rfl
  have hangle : 2*π*(n:ℝ)*periodFraction θ = (n:ℝ)*θ - ((n:ℤ)*m : ℤ)*(2*π) := by
    rw [hfrac, Int.cast_mul, Int.cast_natCast]
    calc
      _ = (n:ℝ) * ((θ/(2*π))*(2*π)) - ((n:ℝ)*(m:ℝ))*(2*π) := by ring
      _ = _ := by rw [div_mul_cancel₀ θ (show 2*π ≠ 0 by positivity)]
  rw [hangle]
  exact Real.sin_sub_int_mul_two_pi _ _

private theorem integral_cos_term (j : ℕ) (a θ : ℝ) :
    (∫ x in (0:ℝ)..periodFraction θ, 2*a*Real.cos ((2*π*((j:ℝ)+1))*x)) =
      (1/π) * (a / ((j:ℝ)+1) * Real.sin (((j:ℝ)+1)*θ)) := by
  have hh : 2*π*((j:ℝ)+1) ≠ 0 := by positivity
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left Real.cos hh,
    integral_cos, mul_zero, Real.sin_zero, sub_zero, smul_eq_mul]
  have hs := sin_periodFraction (j+1) θ
  rw [Nat.cast_add, Nat.cast_one] at hs
  rw [hs]
  field_simp [Real.pi_ne_zero, show (j:ℝ)+1 ≠ 0 by positivity]
  <;> ring

/-- Closed-arc mass for a nonnegative even finite density. -/
theorem densityMeasure_arc_formula (p : Spectrum) {D : ℕ} (hw : Within p (D:ℤ))
    (he : Laurent.CoeffEven p) (hp : ∀ y, 0 ≤ (Laurent.eval p y).re) (θ : ℝ) :
    (Laurent.densityMeasure p).real (primitiveArc (periodFraction θ)) =
      p.coeff 0 * periodFraction θ + (1/π) * ∑ j ∈ Finset.range D,
        p.coeff ((j:ℤ)+1) / ((j:ℝ)+1) * Real.sin (((j:ℝ)+1)*θ) := by
  let u := periodFraction θ
  have hu : 0 ≤ u := Int.fract_nonneg _
  have hu' : u < 1 := Int.fract_lt_one _
  have hc : Continuous (fun y => (Laurent.eval p y).re) :=
    Complex.continuous_re.comp (Laurent.continuous_eval p)
  rw [Laurent.densityMeasure, withDensity_real_apply _ (arc_closed _).measurableSet,
    ← integral_eq_lintegral_of_nonneg_ae (f := fun y => (Laurent.eval p y).re)
      (Eventually.of_forall hp) hc.aestronglyMeasurable, integral_arc _ hc hu hu']
  simp_rw [eval_re_cos p hw he]
  let g (j : ℕ) (x : ℝ) := 2 * p.coeff ((j:ℤ)+1) * Real.cos (2*π*((j:ℝ)+1)*x)
  have hg (j : ℕ) : Continuous (g j) := by unfold g; fun_prop
  have hgs := continuous_finsetSum (Finset.range D) (fun j _ => hg j)
  change (∫ x in (0:ℝ)..periodFraction θ, p.coeff 0 + ∑ j ∈ Finset.range D, g j x) = _
  rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _) (hgs.intervalIntegrable _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_finsetSum (fun j _ => (hg j).intervalIntegrable _ _)]
  simp only [g, sub_zero, smul_eq_mul, integral_cos_term, Finset.mul_sum, u]
  <;> ring

namespace Construction

private theorem stage_arc (t : ℕ) (θ : ℝ) :
    (StageMoments.probability separation factors t : Measure Torus).real (primitiveArc (periodFraction θ)) =
      periodFraction θ + (1/π) * ∑ j ∈ Finset.range (radius t), primitiveSineTerm μ θ j := by
  change (Laurent.densityMeasure (StageMoments.stageProduct q L t)).real _ = _
  rw [← density_eq_product]
  have he : Laurent.CoeffEven (density t) := by
    rw [density_eq_product]; exact StageMoments.even_stageProduct factors L t
  have hp : ∀ y, 0 ≤ (Laurent.eval (density t) y).re := by
    rw [density_eq_product]; exact StageMoments.nonneg_stageProduct factors L t
  have h0 : (density t).coeff 0 = 1 := by
    rw [density_eq_product, StageMoments.coeff_zero_stageProduct separation factors.normalized]
  rw [densityMeasure_arc_formula _ (within_density t) he hp, h0, one_mul]
  apply congrArg (fun z : ℝ => periodFraction θ + (1/π)*z)
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  have hcut : |(j:ℤ)+1| ≤ (radius t:ℤ) := by rw [abs_of_nonneg (by positivity)]; omega
  rw [primitiveSineTerm, fsCoeff_on_radius t _ hcut, Complex.ofReal_re]

/-- The normalized CDF in radian coordinates is the absolutely convergent sine series. -/
theorem primitive_eq_sineSeries (θ : ℝ) :
    primitive μ θ = (1/π) * ∑' j : ℕ, primitiveSineTerm μ θ j := by
  let P := StageMoments.probability separation factors
  have hP : Tendsto P (tailU : Filter ℕ) (𝓝 μ) := by
    simpa only [μ, weakLimit, Tendsto, ← Ultrafilter.coe_map, P] using
      (Ultrafilter.map P tailU).le_nhds_lim
  letI : NullSingletonClass (μ : Measure Torus) := nullSingleton_measure
  let s := primitiveArc (periodFraction θ)
  have harc := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hP
    (arc_null_frontier (μ : Measure Torus) (periodFraction θ))
  have hmass : Tendsto (fun t => (P t : Measure Torus).real s) (tailU : Filter ℕ)
      (𝓝 ((μ : Measure Torus).real s)) :=
    (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp harc
  have hs := (summable_primitiveSineTerm μ zero_le_one blockSum_le_one θ).hasSum.tendsto_sum_nat
  have hfin := (hs.comp radius_strictMono.tendsto_atTop).mono_left (Ultrafilter.of_le atTop)
  have hval : Tendsto (fun t => (P t : Measure Torus).real s) (tailU : Filter ℕ)
      (𝓝 (periodFraction θ + (1/π) * ∑' j : ℕ, primitiveSineTerm μ θ j)) :=
    (tendsto_const_nhds.add (hfin.const_mul (1/π))).congr fun t => (stage_arc t θ).symm
  have h := tendsto_nhds_unique hmass hval
  change (μ : Measure Torus).real s - (μ : Measure Torus).real univ * periodFraction θ = _
  rw [h, show (μ : Measure Torus).real univ = 1 by simp [Measure.real], one_mul]
  ring

theorem hasSum_primitive_sine (θ : ℝ) :
    HasSum (fun j : ℕ => (1/π) * primitiveSineTerm μ θ j) (primitive μ θ) := by
  rw [primitive_eq_sineSeries]
  exact (summable_primitiveSineTerm μ zero_le_one blockSum_le_one θ).hasSum.mul_left _

end Construction
end Holland.Counterexample
