-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Holland.Counterexample.EnvelopeFactor
import Mathlib.Tactic

/-! # The exact second moment of the ordinary harmonic factor (6) -/

@[expose] public noncomputable section

namespace Holland.Counterexample

open MeasureTheory

theorem integral_lacunarySquare_second {R : ℕ} (hR : 0 < R) :
    (∫ t, (Laurent.eval (lacunarySquare R) t).re^2 ∂haar) =
      2 - ∑ i ∈ Finset.range R, amplitude R i^4 := by
  have hmoment := EnvelopeFactor.square_second_eq R (amplitude R) (amplitude_sq_sum hR)
  rw [EnvelopeFactor.square_amplitude] at hmoment
  apply Eq.trans _ hmoment
  apply Complex.ofReal_inj.mp
  rw [← integral_complex_ofReal, ← Laurent.integral_eval]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun t => by
    simp only [Complex.ofReal_pow, (coeffEven_lacunarySquare R).ofReal_re_eval, Laurent.eval_pow]

end Holland.Counterexample
