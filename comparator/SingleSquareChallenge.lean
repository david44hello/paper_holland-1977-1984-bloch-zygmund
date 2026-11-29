-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module
public import Holland.Counterexample.ACSequence
public import Holland.Counterexample.ACCompletion
import Mathlib.Tactic

/-! Independent statements for Proposition 3.2 and its Fourier identification.
Both targets use the underlying measure of the concrete probability. -/

@[expose] public noncomputable section
namespace Holland.Counterexample.ACWitness

open MeasureTheory Filter ACCompletion
open scoped Topology ENNReal

def g : Boundary := boundary ACSequence.term
def G : ℂ → ℂ := diskFunction g
def P (x : Torus) : ℝ := 3 * ‖g x‖ ^ 2
def scaled : Measure Torus := (3 : ℝ≥0∞) • squareMeasure g

theorem g_norm : ‖g‖^2 = 1/3 := by sorry

def ν : ProbabilityMeasure Torus := ⟨scaled, ⟨by
  rw [scaled, Measure.smul_apply, squareMeasure_univ, g_norm, smul_eq_mul]
  norm_num [ENNReal.ofReal_div_of_pos]
  exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)⟩⟩

theorem single_square :
    Paper.HardyTwo G ∧ HasTaylorCoefficients G (fun n => fourierCoeff g (n : ℤ)) ∧
    (∀ n : ℕ, (fourierCoeff g (n : ℤ)).im = 0 ∧ 0 ≤ (fourierCoeff g (n : ℤ)).re) ∧
    Tendsto (fun r : ℝ => ∫ t, ‖G ((r : ℂ) * fourier 1 t) - g t‖ ^ 2 ∂haar)
      (𝓝[<] 1) (𝓝 0) ∧
    ‖g‖ ^ 2 = 1/3 ∧ (∀ t, P t = ‖g t‖ ^ 2 / ‖g‖ ^ 2) ∧ Integrable P haar ∧
    ¬ MemLp P 2 haar ∧ (ν : Measure Torus) = haar.withDensity (fun t => ENNReal.ofReal (P t)) ∧
    NonnegCoefficients ν ∧ Tendsto (blockSum ν) atTop (𝓝 0) ∧
    LittleZygmund ν ∧ Zygmund ν ∧ (∫⁻ t, ENNReal.ofReal (P t ^ 2) ∂haar) = ∞ := by
  sorry

theorem coeff_eq_density (n : ℤ) :
    fsCoeff ν n = fourierCoeff (fun x => (P x : ℂ)) n := by
  sorry

end Holland.Counterexample.ACWitness
