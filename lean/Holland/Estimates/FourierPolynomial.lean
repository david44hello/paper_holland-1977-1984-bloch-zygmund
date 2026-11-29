-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Holland.Defs.Basic
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic

/-! # Finite Laurent polynomials on the normalized circle -/

@[expose] public noncomputable section
namespace Holland.Estimates

open MeasureTheory
open scoped ComplexConjugate

abbrev Poly := AddMonoidAlgebra ℂ ℤ

def character (x : Torus) : Multiplicative ℤ →* ℂ where
  toFun n := fourier n.toAdd x
  map_one' := fourier_zero
  map_mul' _ _ := fourier_add

def evaluate (x : Torus) : Poly →ₐ[ℂ] ℂ := AddMonoidAlgebra.lift ℂ ℂ ℤ (character x)

theorem evaluate_sum (x : Torus) (p : Poly) :
    evaluate x p = ∑ n ∈ p.coeff.support, p.coeff n * fourier n x := by
  rw [evaluate, AddMonoidAlgebra.lift_apply']
  rfl

theorem integrable_evaluate (μ : Measure Torus) [IsFiniteMeasure μ] (p : Poly) :
    Integrable (fun x => evaluate x p) μ := by
  simp_rw [evaluate_sum]
  apply integrable_finsetSum
  intro n _
  exact ((fourier n).continuous.const_mul (p.coeff n)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem integral_evaluate (μ : Measure Torus) [IsFiniteMeasure μ] (p : Poly) :
    ∫ x, evaluate x p ∂μ = ∑ n ∈ p.coeff.support, p.coeff n * fsCoeff μ (-n) := by
  simp_rw [evaluate_sum]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro n _
    simp [integral_const_mul, fsCoeff]
  · intro n _
    exact ((fourier n).continuous.const_mul (p.coeff n)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

theorem fsCoeff_neg (μ : Measure Torus) (n : ℤ) : fsCoeff μ (-n) = conj (fsCoeff μ n) := by
  unfold fsCoeff
  rw [← integral_conj]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => fourier_neg

theorem norm_fsCoeff_le_one (μ : Measure Torus) [IsProbabilityMeasure μ] (n : ℤ) :
    ‖fsCoeff μ n‖ ≤ 1 := by
  have h : ∀ᵐ x : Torus ∂μ, ‖fourier (-n) x‖ ≤ 1 :=
    Filter.Eventually.of_forall fun x => (Circle.norm_coe _).le
  simpa [fsCoeff] using norm_integral_le_of_norm_le_const h

def mass (p : Poly) : ℝ := ∑ n ∈ p.coeff.support, ‖p.coeff n‖

theorem coeff_mul_bound (p q : Poly) (m : ℤ) (c : ℝ) (hq : ∀ n, ‖q.coeff n‖ ≤ c) :
    ‖(p*q).coeff m‖ ≤ mass p * c := by
  rw [AddMonoidAlgebra.coeff_mul_apply_left, Finsupp.sum, mass, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hq _) (norm_nonneg _)

theorem nonzero_coeff_mul (p q : Poly) (m : ℤ) (h : (p*q).coeff m ≠ 0) :
    ∃ a ∈ p.coeff.support, m-a ∈ q.coeff.support := by
  classical
  by_contra! hn
  apply h
  rw [AddMonoidAlgebra.coeff_mul_apply_left, Finsupp.sum]
  apply Finset.sum_eq_zero
  intro i hi
  have hz := Finsupp.notMem_support_iff.mp (hn i hi)
  rw [show -i + m = m-i by omega, hz, mul_zero]

end Holland.Estimates
