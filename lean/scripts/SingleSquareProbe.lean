-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

import Holland.Counterexample.ACWitness

/-! Check that the concrete witnesses deliver an existential single-square result
with the same L² radial trace used to define the probability density. -/

namespace Holland.Verification

open MeasureTheory Filter Counterexample
open scoped Topology ENNReal

example : ACWitness.g = ACCompletion.boundary ACSequence.term := rfl
example : ACWitness.G = ACCompletion.diskFunction ACWitness.g := rfl
example (x : Torus) : ACWitness.P x = 3 * ‖ACWitness.g x‖ ^ 2 := rfl
example : ACWitness.scaled = (3 : ℝ≥0∞) • ACCompletion.squareMeasure ACWitness.g := rfl

example : (ACWitness.ν : Measure Torus) = ACWitness.scaled := rfl

example (n : ℤ) :
    fsCoeff ACWitness.scaled n = fourierCoeff (fun x => (ACWitness.P x : ℂ)) n :=
  ACWitness.coeff_eq_density n

example : ∃ (G : ℂ → ℂ) (g : ACCompletion.Boundary) (P : Torus → ℝ)
    (ν : ProbabilityMeasure Torus),
    Paper.HardyTwo G ∧ HasTaylorCoefficients G (fun n => fourierCoeff g (n : ℤ)) ∧
    (∀ n : ℕ, (fourierCoeff g (n : ℤ)).im = 0 ∧ 0 ≤ (fourierCoeff g (n : ℤ)).re) ∧
    Tendsto (fun r : ℝ => ∫ t, ‖G ((r : ℂ) * fourier 1 t) - g t‖ ^ 2 ∂haar)
      (𝓝[<] 1) (𝓝 0) ∧
    ‖g‖ ^ 2 = 1/3 ∧ (∀ t, P t = ‖g t‖ ^ 2 / ‖g‖ ^ 2) ∧ Integrable P haar ∧
    ¬ MemLp P 2 haar ∧ (ν : Measure Torus) = haar.withDensity (fun t => ENNReal.ofReal (P t)) ∧
    NonnegCoefficients ν ∧ Tendsto (blockSum ν) atTop (𝓝 0) ∧ LittleZygmund ν ∧ Zygmund ν ∧
    (∫⁻ t, ENNReal.ofReal (P t ^ 2) ∂haar) = ∞ :=
  ⟨ACWitness.G, ACWitness.g, ACWitness.P, ACWitness.ν, ACWitness.single_square⟩

#print axioms Holland.Counterexample.ACWitness.single_square
#print axioms Holland.Counterexample.ACWitness.coeff_eq_density

end Holland.Verification
