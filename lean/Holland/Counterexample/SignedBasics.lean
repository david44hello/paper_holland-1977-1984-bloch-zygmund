-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Holland.Counterexample.SignedZygmund
public import Holland.Counterexample.CesaroEnergy
public import Holland.Counterexample.FourierLimit
public import Mathlib.Analysis.BoundedVariation
import Mathlib.Tactic

/-! # Evenness, bounded variation, and symmetric Fourier energy for a finite signed measure -/

@[expose] public noncomputable section

namespace Holland.Counterexample.SignedDyadic

open MeasureTheory Filter Set
open scoped Topology ENNReal ComplexConjugate Real

theorem finite_measure_ext {P Q : Measure Torus} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (h : ∀ n, fsCoeff P n = fsCoeff Q n) : P = Q := by
  have hmassR : P.real univ = Q.real univ := by
    have hh := congrArg Complex.re (h 0)
    simpa [fsCoeff, integral_const, Complex.real_smul] using hh
  have hmass : P univ = Q univ := (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hmassR
  by_cases hzero : P univ = 0
  · rw [Measure.measure_univ_eq_zero.mp hzero,Measure.measure_univ_eq_zero.mp (hmass.symm.trans hzero)]
  let c := (P univ)⁻¹
  have hpos : c*(P univ) = 1 := ENNReal.inv_mul_cancel hzero (measure_ne_top _ _)
  let m₁ : ProbabilityMeasure Torus := ⟨c • P, ⟨by simpa only [Measure.smul_apply, smul_eq_mul] using hpos⟩⟩
  let m₂ : ProbabilityMeasure Torus := ⟨c • Q, ⟨by simpa only [Measure.smul_apply, smul_eq_mul, ← hmass] using hpos⟩⟩
  have hm : m₁ = m₂ := probability_ext_fourier fun n => by
    change (∫ t, fourier (-n) t ∂(c • P)) = (∫ t, fourier (-n) t ∂(c • Q))
    simpa only [fsCoeff,integral_smul_measure] using congrArg (fun z : ℂ => c.toReal • z) (h n)
  have he := congrArg (fun m : ProbabilityMeasure Torus => P univ • (m:Measure Torus)) hm
  change P univ • (c • P) = P univ • (c • Q) at he
  rw [smul_smul, smul_smul, mul_comm _ c, hpos,one_smul,one_smul] at he
  exact he

private theorem fsCoeff_flip (m : Measure Torus) (n : ℤ) :
    fsCoeff (Measure.map Neg.neg m) n = fsCoeff m (-n) := by
  rw [fsCoeff,integral_map measurable_neg.aemeasurable (fourier (-n)).continuous.aestronglyMeasurable]
  exact integral_congr_ae (Eventually.of_forall fun x => char_neg_arg (-n) x)

theorem even_of_nonnegative (s : Signed) (h : Nonnegative s) : s.map Neg.neg = s := by
  let p := pos s
  let q := neg s
  have addc (m v : Measure Torus) [IsFiniteMeasure m] [IsFiniteMeasure v] (n : ℤ) :
      fsCoeff (m+v) n = fsCoeff m n + fsCoeff v n :=
    integral_add_measure ((fourier (-n)).continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
      ((fourier (-n)).continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
  have he : Measure.map Neg.neg p + q = p + Measure.map Neg.neg q := by
    apply finite_measure_ext
    intro n
    rw [addc,addc,fsCoeff_flip,fsCoeff_flip]
    have hs : coeff s (-n) = coeff s n := by
      rw [coeff_neg, ← coeff_real s h n, Complex.conj_ofReal]
    change fsCoeff p (-n) - fsCoeff q (-n) = fsCoeff p n - fsCoeff q n at hs
    linear_combination hs
  apply VectorMeasure.ext
  intro S hS
  rw [VectorMeasure.map_apply s measurable_neg hS, s.apply_eq_posPart_real_sub_negPart_real (measurable_neg hS),
    s.apply_eq_posPart_real_sub_negPart_real hS]
  have hS' := congrArg (fun μ : Measure Torus => μ.real S) he
  rw [measureReal_add_apply, measureReal_add_apply] at hS'
  have hmap (m : Measure Torus) : (Measure.map Neg.neg m).real S = m.real (Neg.neg ⁻¹' S) := by
    rw [Measure.real,Measure.map_apply measurable_neg hS]; rfl
  rw [hmap,hmap] at hS'
  change p.real (Neg.neg ⁻¹' S) - q.real (Neg.neg ⁻¹' S) = p.real S - q.real S
  linarith

theorem cesaro_vanishing (s : Signed) {B : ℝ} (hb : ∀ k, blocks s k ≤ B) :
    Tendsto (fun N : ℕ => (∑ n ∈ Finset.Icc (-(N:ℤ)) (N:ℤ), ‖coeff s n‖^2)/(2*N+1:ℝ)) atTop (𝓝 0) :=
  CesaroEnergy.symmetric_mean_tendsto (coeff s) (fun n => by simp only [coeff_neg,Complex.norm_conj]) hb

/-- Subtraction of two real functions of bounded variation. -/
private theorem variation_sub {f g : ℝ → ℝ} {S : Set ℝ} (hf : BoundedVariationOn f S)
    (hg : BoundedVariationOn g S) : BoundedVariationOn (fun x => f x-g x) S := by
  apply ne_of_lt
  refine lt_of_le_of_lt (b := eVariationOn f S + eVariationOn g S) ?_ (ENNReal.add_lt_top.mpr ⟨hf.lt_top,hg.lt_top⟩)
  apply iSup_le
  rintro ⟨n,m⟩
  calc
    _ ≤ ∑ i ∈ Finset.range n, (edist (f (m.val (i+1))) (f (m.val i)) + edist (g (m.val (i+1))) (g (m.val i))) := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [sub_eq_add_neg,edist_neg_neg] using
        edist_add_add_le (f (m.val (i+1))) (-g (m.val (i+1))) (f (m.val i)) (-g (m.val i))
    _ ≤ _ := by
      rw [Finset.sum_add_distrib]
      exact add_le_add (eVariationOn.sum_le m.property.1 m.property.2) (eVariationOn.sum_le m.property.1 m.property.2)

theorem endpoints (s : Signed) (hs : Atomless s) :
    radianPrimitive s 0 = 0 ∧ radianPrimitive s (2*π) = 0 := by
  have hzero : primitiveArc 0 = {0} := by simp [primitiveArc]
  simp [radianPrimitive,periodFraction,hzero,hs 0,Real.pi_ne_zero]

private theorem arc_whole : primitiveArc 1 = univ := by
  apply eq_univ_of_forall
  intro x
  exact ⟨rep x,⟨(rep_bounds x).1,(rep_bounds x).2.le⟩,coe_rep x⟩

theorem boundedVariation (s : Signed) (hs : Atomless s) :
    BoundedVariationOn (radianPrimitive s) (Icc 0 (2*π)) := by
  let z (θ : ℝ) := θ/(2*π)
  let cdf (μ : Measure Torus) (θ : ℝ) := μ.real (primitiveArc (z θ))
  let L := fun θ => cdf (pos s) θ + (neg s).real univ * z θ
  let R := fun θ => cdf (neg s) θ + (pos s).real univ * z θ
  have hz : Monotone z := fun a b h => div_le_div_of_nonneg_right h (by positivity)
  have hc (μ : Measure Torus) [IsFiniteMeasure μ] : Monotone (cdf μ) := fun a b hab =>
    measureReal_mono (image_mono (Icc_subset_Icc le_rfl (hz hab)))
  have hL : Monotone L := (hc _).add (hz.const_mul (measureReal_nonneg (μ := neg s)))
  have hR : Monotone R := (hc _).add (hz.const_mul (measureReal_nonneg (μ := pos s)))
  have hb {f : ℝ → ℝ} (h : Monotone f) : BoundedVariationOn f (Icc 0 (2*π)) := by
    simpa only [univ_inter] using (h.monotoneOn univ).locallyBoundedVariationOn 0 (2*π) (mem_univ _) (mem_univ _)
  have eq (θ : ℝ) (hθ : θ ∈ Icc 0 (2*π)) : radianPrimitive s θ = L θ - R θ := by
    have hper : 0 < 2*π := by positivity
    have hbase : s univ = (pos s).real univ - (neg s).real univ := s.apply_eq_posPart_real_sub_negPart_real MeasurableSet.univ
    rcases hθ.2.eq_or_lt with he | he
    · subst θ
      rw [(endpoints s hs).2]
      simp [L,R,cdf,z,hper.ne',arc_whole,add_comm]
    · have hfrac : periodFraction θ = z θ := Int.fract_eq_self.mpr ⟨div_nonneg hθ.1 hper.le,
          (div_lt_one hper).2 he⟩
      have hmeas (y : ℝ) : MeasurableSet (primitiveArc y) :=
        (isCompact_Icc.image (AddCircle.continuous_mk' (p := (1:ℝ)))).isClosed.measurableSet
      rw [radianPrimitive,hfrac,s.apply_eq_posPart_real_sub_negPart_real (hmeas _),hbase]
      dsimp only [L,R,cdf]
      ring
  change eVariationOn (radianPrimitive s) _ ≠ ⊤
  rw [eVariationOn.congr eq]
  exact variation_sub (hb hL) (hb hR)

end Holland.Counterexample.SignedDyadic
