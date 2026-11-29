-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Holland.Counterexample.PowerEnergy
public import Holland.Counterexample.WitnessEnergy
import Mathlib.Tactic

/-! # Summability above exponent two for the concrete product measure -/

@[expose] public noncomputable section

namespace Holland.Counterexample.Construction

/-- Direct product-moment proof of the witness's positive-frequency summability. -/
theorem summable_positiveCoeff_rpow_product (s : ℝ) (hs : 2 < s) :
    Summable (fun j ↦ Paper.positiveCoeff μ j ^ s) := by
  apply Energy.summable_positiveCoeff_rpow_of_stage_bound
    (B := Real.exp (Energy.pSeriesSum (s / 2) ^ 2 * Energy.pSeriesSum s)) μ density (fun t ↦ (radius t : ℤ))
    (fun N ↦ ⟨N, by exact_mod_cast radius_strictMono.id_le N⟩) fsCoeff_on_radius (by linarith : 0 < s)
  intro t
  rw [density_eq_product]
  exact Energy.rpowMass_lacunaryProduct_le (R := R) separation
    (fun i ↦ lt_of_lt_of_le (by decide : 0 < 2) (size_ge_two i))
    (fun i ↦ by linarith [harmonic_ge_stage i, Nat.cast_nonneg (α := ℝ) i]) hs t

end Holland.Counterexample.Construction
