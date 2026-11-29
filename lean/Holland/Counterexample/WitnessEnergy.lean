-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Holland.Counterexample.Energy
public import Holland.Counterexample.Witness
import Mathlib.Tactic

/-! # Fourier coefficient energy of the concrete product measure -/

@[expose] public noncomputable section

namespace Holland.Counterexample.Construction

theorem density_sq_growth (t : ℕ) : (7 / 4 : ℝ) ^ t ≤ ((density t) ^ 2).coeff 0 := by
  rw [density_eq_product]
  exact Energy.stageProduct_sq_growth separation
    (fun i ↦ square_second_ge_seven_fourths (lt_of_lt_of_le (by decide : 0 < 2) (size_ge_two i))
      (harmonic_ge_four i)) t

theorem not_summable_positiveCoeff_sq : ¬ Summable (fun j ↦ Paper.positiveCoeff μ j ^ 2) :=
  Energy.not_summable_positiveCoeff_sq μ density (fun t ↦ (radius t : ℤ)) within_density
    (fun t ↦ by rw [density_eq_product]; exact StageMoments.even_stageProduct factors L t)
    fsCoeff_on_radius density_sq_growth

end Holland.Counterexample.Construction
