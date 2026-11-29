-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Holland.Counterexample.MeasureWitness
public import Holland.Counterexample.Zygmund
public import Holland.Counterexample.Bloch
public import Holland.Counterexample.HardyTwo

/-! # A little-Zygmund singular probability measure with nonnegative Fourier coefficients -/

public noncomputable section

namespace Holland.Counterexample.Construction

open MeasureTheory

/-- The three clauses of Theorem 1.1, realized by one concrete measure. -/
theorem counterexample : Paper.Counterexample :=
  ⟨μ, inferInstance, even_measure, singular_measure, nullSingleton_measure,
    nonnegative_coefficients, fsCoeff_zero _, blockSum_le_one, tendsto_blockSum_zero,
    littleZygmund_measure, zygmund_measure, fun _ hz => herglotz_re_pos μ hz,
    herglotz_taylor μ, littleBloch_of_block_decay μ blockSum_le_one tendsto_blockSum_zero,
    not_hardyTwo_herglotz, not_summable_positiveCoeff_sq, summable_positiveCoeff_rpow⟩

end Holland.Counterexample.Construction
