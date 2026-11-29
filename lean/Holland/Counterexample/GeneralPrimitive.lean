-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Holland.Counterexample.Primitive
public import Holland.Counterexample.FourierLimit
public import Holland.Counterexample.SineEstimates
public import Holland.Counterexample.DyadicKernel
import all Holland.Counterexample.Primitive
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic

/-! # Primitives from stabilized finite densities

The digits through radius D t determine the whole polynomial at stage t.
As these radii tend to infinity, the associated probabilities converge weakly.
A bounded dyadic block sum excludes atoms, so weak convergence gives convergence
of closed-arc masses, including arcs with an endpoint at zero.
-/

@[expose] public noncomputable section

namespace Holland.Counterexample.GeneralPrimitive

open MeasureTheory Filter Set
open scoped Topology Real

/-- Data supplied by a sequence of finite probability densities with stabilized digits. -/
structure Approximation (ν : ProbabilityMeasure Torus) (p : ℕ → Spectrum) (D : ℕ → ℕ) : Prop where
  within : ∀ t, Within (p t) (D t : ℤ)
  even : ∀ t, Laurent.CoeffEven (p t)
  nonneg : ∀ t x, 0 ≤ (Laurent.eval (p t) x).re
  normalized : ∀ t, (p t).coeff 0 = 1
  radius_tendsto : Tendsto D atTop atTop
  coeff_on_radius : ∀ t (n : ℤ), |n| ≤ (D t : ℤ) → fsCoeff ν n = ((p t).coeff n : ℂ)

namespace Approximation

variable {ν : ProbabilityMeasure Torus} {p : ℕ → Spectrum} {D : ℕ → ℕ}
variable (H : Approximation ν p D)

/-- The probability with the actual stage polynomial as its density. -/
def stageProbability (t : ℕ) : ProbabilityMeasure Torus :=
  ⟨Laurent.densityMeasure (p t),
   Laurent.isProbabilityMeasure_densityMeasure (H.nonneg t) (H.normalized t)⟩

include H

theorem tendsto_stageProbability : Tendsto H.stageProbability atTop (𝓝 ν) := by
  apply tendsto_of_stable_fourier
  intro n
  filter_upwards [H.radius_tendsto.eventually_ge_atTop n.natAbs] with t ht
  have hn : |n| ≤ (D t : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast ht
  change fsCoeff (Laurent.densityMeasure (p t)) n = fsCoeff ν n
  rw [Laurent.fsCoeff_densityMeasure (H.even t) (H.nonneg t), H.coeff_on_radius t n hn]

/-- Finite arc masses are partial sums of the limiting coefficients up to the stage radius. -/
theorem stage_arc (t : ℕ) (θ : ℝ) :
    (H.stageProbability t : Measure Torus).real (primitiveArc (periodFraction θ)) =
      periodFraction θ + (1/π) * ∑ j ∈ Finset.range (D t), primitiveSineTerm ν θ j := by
  change (Laurent.densityMeasure (p t)).real _ = _
  rw [densityMeasure_arc_formula _ (H.within t) (H.even t) (H.nonneg t), H.normalized t, one_mul]
  apply congrArg (fun z : ℝ => periodFraction θ + (1/π)*z)
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  have hcut : |(j:ℤ)+1| ≤ (D t:ℤ) := by rw [abs_of_nonneg (by positivity)]; omega
  rw [primitiveSineTerm, H.coeff_on_radius t _ hcut, Complex.ofReal_re]

theorem tendsto_arc {B : ℝ} (hb : ∀ k, blockSum ν k ≤ B) (u : ℝ) :
    Tendsto (fun t => (H.stageProbability t : Measure Torus).real (primitiveArc u)) atTop
      (𝓝 ((ν : Measure Torus).real (primitiveArc u))) := by
  let _ : NullSingletonClass (ν : Measure Torus) := nullSingletonClass_of_blockSum_le _ B hb
  have ht := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    H.tendsto_stageProbability (arc_null_frontier (ν : Measure Torus) u)
  exact (ENNReal.continuousAt_toReal (measure_ne_top (ν : Measure Torus) _)).tendsto.comp ht

/-- The normalized interval CDF, in radians, equals its absolutely convergent sine series. -/
theorem primitive_eq_sineSeries {B : ℝ} (hb : ∀ k, blockSum ν k ≤ B) (θ : ℝ) :
    primitive ν θ = (1/π) * ∑' j : ℕ, primitiveSineTerm ν θ j := by
  have hB : 0 ≤ B := (blockSum_nonneg ν 0).trans (hb 0)
  have hs := (summable_primitiveSineTerm ν hB hb θ).hasSum.tendsto_sum_nat
  have hpartial := hs.comp H.radius_tendsto
  have hval : Tendsto (fun t => (H.stageProbability t : Measure Torus).real
      (primitiveArc (periodFraction θ))) atTop
      (𝓝 (periodFraction θ + (1/π) * ∑' j : ℕ, primitiveSineTerm ν θ j)) :=
    (tendsto_const_nhds.add (hpartial.const_mul (1/π))).congr fun t => (H.stage_arc t θ).symm
  have harc := tendsto_nhds_unique (H.tendsto_arc hb (periodFraction θ)) hval
  change (ν : Measure Torus).real (primitiveArc (periodFraction θ)) -
    (ν : Measure Torus).real univ * periodFraction θ = _
  rw [harc, show (ν : Measure Torus).real univ = 1 by simp [Measure.real], one_mul]
  ring

theorem hasSum_primitive_sine {B : ℝ} (hb : ∀ k, blockSum ν k ≤ B) (θ : ℝ) :
    HasSum (fun j : ℕ => (1/π) * primitiveSineTerm ν θ j) (primitive ν θ) := by
  rw [H.primitive_eq_sineSeries hb]
  exact (summable_primitiveSineTerm ν ((blockSum_nonneg ν 0).trans (hb 0)) hb θ).hasSum.mul_left _

theorem secondDifference_le_weightedKernel {B : ℝ} (hb : ∀ k, blockSum ν k ≤ B)
    (θ : ℝ) {h : ℝ} (hh : 0 < h) :
    |secondDifference (primitive ν) θ h| ≤ (4/π)*h*(∑' k : ℕ, blockSum ν k * dyadicKernel h k) := by
  let d (j : ℕ) := primitiveSineTerm ν (θ+h) j + primitiveSineTerm ν (θ-h) j -
    2 * primitiveSineTerm ν θ j
  have hs : HasSum (fun j => (1/π)*d j) (secondDifference (primitive ν) θ h) := by
    unfold secondDifference
    have hsum := ((H.hasSum_primitive_sine hb (θ+h)).add (H.hasSum_primitive_sine hb (θ-h))).sub
      ((H.hasSum_primitive_sine hb θ).mul_left 2)
    apply hsum.congr_fun
    intro j
    dsimp only [d]
    ring
  calc
    |secondDifference (primitive ν) θ h| = ‖∑' j, (1/π)*d j‖ := by
      rw [hs.tsum_eq, Real.norm_eq_abs]
    _ ≤ ∑' j, ‖(1/π)*d j‖ := norm_tsum_le_tsum_norm hs.summable.norm
    _ = (1/π) * ∑' j, |d j| := by
      simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1/π),
        tsum_mul_left]
    _ ≤ (1/π) * ((4*h)*(∑' k : ℕ, blockSum ν k * dyadicKernel h k)) :=
      mul_le_mul_of_nonneg_left (sineDifference_sum_le ν hb θ hh) (by positivity)
    _ = _ := by ring

/-- Bounded blocks give the Zygmund constant 16 B / π. -/
theorem zygmund {B : ℝ} (hb : ∀ k, blockSum ν k ≤ B) : Zygmund ν := by
  refine ⟨nullSingletonClass_of_blockSum_le _ B hb, (16/π)*B, ?_⟩
  intro θ h hh
  calc
    _ ≤ (4/π)*h*(∑' k : ℕ, blockSum ν k * dyadicKernel h k) :=
      H.secondDifference_le_weightedKernel hb θ hh
    _ ≤ (4/π)*h*(4*B) :=
      mul_le_mul_of_nonneg_left (weightedKernel_le hh (blockSum_nonneg ν) hb) (by positivity)
    _ = (16/π)*B*h := by ring

/-- Decay of the dyadic block sums gives a uniform little-Zygmund estimate in the angle. -/
theorem littleZygmund (ht : Tendsto (blockSum ν) atTop (𝓝 0)) : LittleZygmund ν := by
  obtain ⟨B,hB⟩ := ht.bddAbove_range
  have hb (k : ℕ) : blockSum ν k ≤ B := hB ⟨k,rfl⟩
  refine ⟨nullSingletonClass_of_blockSum_le _ B hb, ?_⟩
  intro ε hε
  obtain ⟨δ,hδ,hsmall⟩ := weightedKernel_small (blockSum_nonneg ν) hb ht
    (show 0 < ε*π/4 by positivity)
  refine ⟨δ,hδ,?_⟩
  intro θ h hh hδh
  calc
    _ ≤ (4/π)*h*(∑' k : ℕ, blockSum ν k * dyadicKernel h k) :=
      H.secondDifference_le_weightedKernel hb θ hh
    _ ≤ (4/π)*h*(ε*π/4) := mul_le_mul_of_nonneg_left (hsmall h hh hδh).le (by positivity)
    _ = ε*h := by field_simp [Real.pi_ne_zero] <;> ring

end Approximation
end Holland.Counterexample.GeneralPrimitive
