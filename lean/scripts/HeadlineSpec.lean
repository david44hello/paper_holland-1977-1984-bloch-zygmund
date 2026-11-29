-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Holland.Defs.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Measure.MutuallySingular

/-! Independent statement side for the three headline theorems.
The only project import supplies the previously reviewed circle and disk conventions. -/

@[expose] public noncomputable section
namespace Holland.Verification

open Filter MeasureTheory Set
open scoped Topology

def coeffNorm (μ : Measure Torus) (j : ℕ) : ℝ :=
  ‖fsCoeff μ ((j + 1 : ℕ) : ℤ)‖

def inHardyTwo (F : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ F disc ∧ BddAbove
    ((fun r : ℝ => ∫ x : Torus, ‖F ((r : ℂ) * fourier 1 x)‖ ^ 2 ∂haar) '' Ico 0 1)

/-- Theorem 1.1, including the disk conclusions for the very same witness. -/
def witnessStatement : Prop :=
  ∃ μ : Measure Torus, IsProbabilityMeasure μ ∧ EvenMeasure μ ∧ μ.MutuallySingular haar ∧
    NullSingletonClass μ ∧ NonnegCoefficients μ ∧ fsCoeff μ 0 = 1 ∧
    (∀ k, blockSum μ k ≤ 1) ∧ Tendsto (blockSum μ) atTop (𝓝 0) ∧
    LittleZygmund μ ∧ Zygmund μ ∧
    (∀ z ∈ disc, 0 < (herglotz μ z).re) ∧
    HasTaylorCoefficients (herglotz μ) (fun n => if n = 0 then 1 else 2 * fsCoeff μ n) ∧
    LittleBloch (herglotz μ) ∧ ¬ inHardyTwo (herglotz μ) ∧
    ¬ Summable (fun j => coeffNorm μ j ^ 2) ∧
    ∀ q : ℝ, 2 < q → Summable (fun j => coeffNorm μ j ^ q)

/-- Proposition 5.1 supplies 1.3(i) even without a global block bound. -/
def countStatement : Prop :=
  ∀ μ : Measure Torus, IsProbabilityMeasure μ →
    ∀ (I : Set ℕ) (w δ : ℝ), 0 < w → 0 < δ → (∀ k ∈ I, collarSum μ k ≤ w) →
      let heavy : Set ℕ := {n | (∃ k ∈ I, n ∈ dyadicBlock k) ∧ δ ≤ ‖fsCoeff μ n‖}
      heavy.Finite ∧ (heavy.ncard : ℝ) ≤ 56 * w / δ ^ 2 ∧
        (I.Finite → (heavy.ncard : ℝ) < 56 * w / δ ^ 2)

def seriesBound (x : ℕ → ℝ) (bound : ℝ) : Prop :=
  Summable x ∧ (∑' j, x j) ≤ bound

/-- Both bounds in 1.3(ii) concern the full positive-frequency series. -/
def summabilityStatement : Prop :=
  ∀ μ : Measure Torus, IsProbabilityMeasure μ → BddAbove (range (blockSum μ)) →
    let M := sSup (range (blockSum μ))
    (∀ q : ℝ, 2 < q → seriesBound (fun j => coeffNorm μ j ^ q)
      (56 * q / (q - 2) * M * (min 1 M) ^ (q - 2))) ∧
    (∀ ε : ℝ, 0 < ε → seriesBound
      (fun j =>
        let x := coeffNorm μ j
        if x = 0 then 0 else x ^ 2 / (1 + Real.log (1 / x)) ^ (1 + ε))
      (56 * (3 + ε) / ε * M))

/-- Through N inclusive. The denominator of the asymptotic ratio is positive for N ≥ 1. -/
def growthStatement : Prop :=
  ∀ μ : Measure Torus, IsProbabilityMeasure μ → BddAbove (range (blockSum μ)) →
    let M := sSup (range (blockSum μ))
    let energy (N : ℕ) := ∑ j ∈ Finset.range N, coeffNorm μ j ^ 2
    (∀ N : ℕ, 1 ≤ N → energy N ≤ 57 * M + 112 * M * max 0 (Real.log (M * Real.logb 2 (2*N)))) ∧
    (Tendsto (blockSum μ) atTop (𝓝 0) →
      Tendsto (fun N : ℕ => energy N / Real.log (Real.log (4*N))) atTop (𝓝 0))

/-- The measure quantifier is inside the forcing side of the equivalence. -/
def envelopeStatement : Prop :=
  ∀ b : ℕ → ℝ, Antitone b → (∀ k, 0 ≤ b k) → BddAbove (range b) →
    ((∀ ν : Measure Torus, IsProbabilityMeasure ν → NonnegCoefficients ν →
      (∀ k, blockSum ν k ≤ b k) → Summable (fun n : ℤ => ‖fsCoeff ν n‖ ^ 2)) ↔
        Summable (fun k : ℕ => b k / ((k : ℝ) + 1)))

/-- Theorem 1.2, without normalization at zero or a sign constraint on a. -/
def blochStatement : Prop :=
  ∀ (F : ℂ → ℂ) (a : ℕ → ℂ), Bloch F → HasTaylorCoefficients F a →
    (∀ z ∈ disc, 0 < (F z).re) →
    let M := blochSemi F
    let u := (F 0).re
    let A (j : ℕ) := ‖a (j + 1)‖
    seriesBound (fun j => A j ^ 4) (48 * M ^ 2 * u ^ 2) ∧
    (∀ q : ℝ, 3 < q → seriesBound (fun j => A j ^ q)
      (2 * (q-1)^2 / (q-3) * (2 * Real.sqrt (Real.exp 1))^q * M^(q-2) * u^2)) ∧
    (∀ ε : ℝ, 0 < ε → seriesBound
      (fun j => A j ^ 3 / (1 + Real.log (1 + M / (2*u) * Real.log (16*((j : ℝ)+1))))^(1+ε))
      (64 * Real.exp (3/2) * (1+ε) / ε * M * u^2))

end Holland.Verification
