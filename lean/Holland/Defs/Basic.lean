-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-! # Circle, dyadic blocks and the two regularity conditions

The Fourier circle has period one. The primitive and its increments have
radian arguments, so the constants attached to the Zygmund seminorm in
the paper use the original units.
-/

@[expose] public noncomputable section
namespace Holland

open MeasureTheory Set Filter
open scoped Topology

abbrev Torus := AddCircle (1 : ℝ)

def haar : Measure Torus := AddCircle.haarAddCircle

def fsCoeff (μ : Measure Torus) (n : ℤ) : ℂ := ∫ x, fourier (-n) x ∂μ

def dyadicBlock (k : ℕ) : Finset ℕ := Finset.Ico (2^k) (2^(k+1))

def blockSum (μ : Measure Torus) (k : ℕ) : ℝ :=
  ∑ n ∈ dyadicBlock k, ‖fsCoeff μ (n : ℤ)‖

def collarSum (μ : Measure Torus) (k : ℕ) : ℝ :=
  max (if k = 0 then 0 else blockSum μ (k-1)) (max (blockSum μ k) (blockSum μ (k+1)))

def NonnegCoefficients (μ : Measure Torus) : Prop :=
  ∀ n, (fsCoeff μ n).im = 0 ∧ 0 ≤ (fsCoeff μ n).re

def EvenMeasure (μ : Measure Torus) : Prop := Measure.map Neg.neg μ = μ

def periodFraction (θ : ℝ) : ℝ := Int.fract (θ / (2 * Real.pi))

def primitive (μ : Measure Torus) (θ : ℝ) : ℝ :=
  let t := periodFraction θ
  μ.real ((fun x : ℝ => (x : Torus)) '' Set.Icc 0 t) - μ.real Set.univ * t

def secondDifference (W : ℝ → ℝ) (θ h : ℝ) := W (θ+h) + W (θ-h) - 2 * W θ

def Zygmund (μ : Measure Torus) : Prop :=
  NullSingletonClass μ ∧ ∃ C : ℝ, ∀ θ h : ℝ, 0 < h → |secondDifference (primitive μ) θ h| ≤ C*h

def LittleZygmund (μ : Measure Torus) : Prop :=
  NullSingletonClass μ ∧ ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ θ h : ℝ, 0 < h → h < δ → |secondDifference (primitive μ) θ h| ≤ ε*h

def herglotz (μ : Measure Torus) (z : ℂ) : ℂ :=
  ∫ t, (fourier 1 t + z) / (fourier 1 t - z) ∂μ

def disc : Set ℂ := Metric.ball 0 1

def blochWeight (F : ℂ → ℂ) (z : ℂ) : ℝ := (1 - ‖z‖^2) * ‖deriv F z‖

def Bloch (F : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ F disc ∧ BddAbove (blochWeight F '' disc)

def blochSemi (F : ℂ → ℂ) : ℝ := sSup (blochWeight F '' disc)

def LittleBloch (F : ℂ → ℂ) : Prop :=
  Bloch F ∧ ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, r < 1 ∧
    ∀ z ∈ disc, r < ‖z‖ → blochWeight F z ≤ ε

def HasTaylorCoefficients (F : ℂ → ℂ) (a : ℕ → ℂ) : Prop :=
  ∀ z ∈ disc, HasSum (fun n : ℕ => a n * z^n) (F z)

theorem fsCoeff_zero (μ : Measure Torus) [IsProbabilityMeasure μ] : fsCoeff μ 0 = 1 := by
  simp [fsCoeff]

theorem blockSum_nonneg (μ : Measure Torus) (k : ℕ) : 0 ≤ blockSum μ k :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

end Holland
