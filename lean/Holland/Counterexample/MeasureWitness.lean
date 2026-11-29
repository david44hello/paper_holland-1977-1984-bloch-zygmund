-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Holland.Counterexample.BlockLimit
public import Holland.Counterexample.WitnessEnergy
public import Holland.Counterexample.Herglotz
public import Holland.Estimates.LayerCake
public import Holland.Estimates.LocalWeak

/-! # The singular measure and the sharp Fourier summability threshold -/

public noncomputable section

namespace Holland.Counterexample.Construction

open MeasureTheory Filter Set
open scoped Topology

theorem summable_positiveCoeff_rpow (q : ℝ) (hq : 2 < q) :
    Summable (fun j => Paper.positiveCoeff μ j ^ q) := by
  have hb : BddAbove (Set.range (blockSum μ)) := ⟨1, by
    rintro _ ⟨k,rfl⟩
    exact blockSum_le_one k⟩
  exact (Estimates.global_power_of_local Estimates.localWeak μ hb q hq).1

/-- The measure conclusions and disk Taylor data hold simultaneously for the
concrete weak limit of the lacunary products. -/
theorem measure_and_coefficients :
    ∃ m : Measure Torus, IsProbabilityMeasure m ∧ EvenMeasure m ∧ m.MutuallySingular haar ∧
      NullSingletonClass m ∧ NonnegCoefficients m ∧ fsCoeff m 0 = 1 ∧
      (∀ k, blockSum m k ≤ 1) ∧ Tendsto (blockSum m) atTop (𝓝 0) ∧
      (∀ z ∈ disc, 0 < (herglotz m z).re) ∧
      HasTaylorCoefficients (herglotz m) (fun n => if n=0 then 1 else 2*fsCoeff m n) ∧
      ¬ Summable (fun j => Paper.positiveCoeff m j ^ 2) ∧
      ∀ q : ℝ, 2 < q → Summable (fun j => Paper.positiveCoeff m j ^ q) :=
  ⟨μ, inferInstance, even_measure, singular_measure, nullSingleton_measure,
    nonnegative_coefficients, fsCoeff_zero _, blockSum_le_one, tendsto_blockSum_zero,
    fun _ hz => herglotz_re_pos μ hz, herglotz_taylor μ,
    not_summable_positiveCoeff_sq, summable_positiveCoeff_rpow⟩

end Holland.Counterexample.Construction
