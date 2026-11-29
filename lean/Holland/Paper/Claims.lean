-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Holland.Defs.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Measure.MutuallySingular

/-! # Quantified headline claims for the focused paper -/

@[expose] public noncomputable section
namespace Holland.Paper

open MeasureTheory Set Filter
open scoped Topology

def positiveCoeff (μ : Measure Torus) (j : ℕ) : ℝ := ‖fsCoeff μ ((j+1 : ℕ) : ℤ)‖

def radialSquare (F : ℂ → ℂ) (r : ℝ) : ℝ :=
  ∫ x : Torus, ‖F ((r : ℂ) * fourier 1 x)‖^2 ∂haar

def HardyTwo (F : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ F disc ∧ BddAbove (radialSquare F '' Set.Ico 0 1)

/-- The witness and all three clauses refer to the same probability measure. -/
def Counterexample : Prop :=
  ∃ μ : Measure Torus, IsProbabilityMeasure μ ∧ EvenMeasure μ ∧ μ.MutuallySingular haar ∧
    NullSingletonClass μ ∧ NonnegCoefficients μ ∧ fsCoeff μ 0 = 1 ∧
    (∀ k, blockSum μ k ≤ 1) ∧ Tendsto (blockSum μ) atTop (𝓝 0) ∧
    LittleZygmund μ ∧ Zygmund μ ∧ (∀ z ∈ disc, 0 < (herglotz μ z).re) ∧
    HasTaylorCoefficients (herglotz μ) (fun n => if n = 0 then 1 else 2 * fsCoeff μ n) ∧
    LittleBloch (herglotz μ) ∧ ¬ HardyTwo (herglotz μ) ∧
    ¬ Summable (fun j => positiveCoeff μ j ^ 2) ∧
    ∀ q : ℝ, 2 < q → Summable (fun j => positiveCoeff μ j ^ q)

def blockSup (μ : Measure Torus) := sSup (Set.range (blockSum μ))

def level (μ : Measure Torus) (I : Set ℕ) (δ : ℝ) : Set ℕ :=
  {n | (∃ k ∈ I, n ∈ dyadicBlock k) ∧ δ ≤ ‖fsCoeff μ n‖}

def LocalWeak : Prop :=
  ∀ μ : Measure Torus, IsProbabilityMeasure μ →
  ∀ (I : Set ℕ) (w δ : ℝ), 0 < w → 0 < δ → (∀ k ∈ I, collarSum μ k ≤ w) →
    (level μ I δ).Finite ∧
    ((level μ I δ).ncard : ℝ) ≤ 56*w/δ^2 ∧
    (I.Finite → ((level μ I δ).ncard : ℝ) < 56*w/δ^2)

def logWeighted (x ε : ℝ) := if x = 0 then 0 else x^2/(1+Real.log (1/x))^(1+ε)

def GlobalSums : Prop :=
  ∀ μ : Measure Torus, IsProbabilityMeasure μ → BddAbove (Set.range (blockSum μ)) →
    (∀ q : ℝ, 2 < q →
      Summable (fun j => positiveCoeff μ j ^ q) ∧
      ∑' j, positiveCoeff μ j ^ q ≤ 56*q/(q-2)*blockSup μ*(min 1 (blockSup μ))^(q-2)) ∧
    (∀ ε : ℝ, 0 < ε → Summable (fun j => logWeighted (positiveCoeff μ j) ε) ∧
      ∑' j, logWeighted (positiveCoeff μ j) ε ≤ 56*(3+ε)/ε*blockSup μ)

def partialEnergy (μ : Measure Torus) (N : ℕ) := ∑ j ∈ Finset.range N, positiveCoeff μ j ^ 2

def PartialGrowth : Prop :=
  ∀ μ : Measure Torus, IsProbabilityMeasure μ → BddAbove (Set.range (blockSum μ)) →
    (∀ N : ℕ, 1 ≤ N → partialEnergy μ N ≤
      57*blockSup μ + 112*blockSup μ*max 0 (Real.log (blockSup μ * Real.logb 2 (2*N)))) ∧
    (Tendsto (blockSum μ) atTop (𝓝 0) →
      Tendsto (fun N : ℕ => partialEnergy μ N / Real.log (Real.log (4*N))) atTop (𝓝 0))

def EnvelopeCriterion : Prop :=
  ∀ b : ℕ → ℝ, Antitone b → (∀ k, 0 ≤ b k) → BddAbove (Set.range b) →
    ((∀ μ : Measure Torus, IsProbabilityMeasure μ → NonnegCoefficients μ →
       (∀ k, blockSum μ k ≤ b k) → Summable (fun n : ℤ => ‖fsCoeff μ n‖^2)) ↔
      Summable (fun k : ℕ => b k / ((k : ℝ)+1)))

def CriticalExponent : Prop := LocalWeak ∧ GlobalSums ∧ PartialGrowth ∧ EnvelopeCriterion

def BlochCoefficientBounds : Prop :=
  ∀ (F : ℂ → ℂ) (a : ℕ → ℂ), Bloch F → HasTaylorCoefficients F a →
    (∀ z ∈ disc, 0 < (F z).re) →
    let M := blochSemi F
    let u := (F 0).re
    (Summable (fun j : ℕ => ‖a (j+1)‖^4) ∧ ∑' j : ℕ, ‖a (j+1)‖^4 ≤ 48*M^2*u^2) ∧
    (∀ q : ℝ, 3 < q → Summable (fun j : ℕ => ‖a (j+1)‖^q) ∧
      ∑' j : ℕ, ‖a (j+1)‖^q ≤ 2*(q-1)^2/(q-3)*(2*Real.sqrt (Real.exp 1))^q*M^(q-2)*u^2) ∧
    (∀ ε : ℝ, 0 < ε →
      let term (j : ℕ) := ‖a (j+1)‖^3 /
        (1+Real.log (1+M/(2*u)*Real.log (16*((j : ℝ)+1))))^(1+ε)
      Summable term ∧ ∑' j, term j ≤ 64*Real.exp (3/2)*(1+ε)/ε*M*u^2)

end Holland.Paper
