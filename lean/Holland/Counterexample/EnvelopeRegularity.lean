-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Holland.Counterexample.EnvelopeWitness
public import Holland.Counterexample.GeneralPrimitive

/-! # Proposition 5.5: regularity of the monotone-envelope witness -/

@[expose] public noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace Holland.Counterexample.Envelope

variable (E : Data)

/-- The finite products for this envelope approximate its law through the stage radii. -/
theorem approximation : GeneralPrimitive.Approximation (law E) (p E) (D E) where
  within := within_p E
  even t := by
    rw [p_prod E t]
    exact StageMoments.even_stageProduct (F E) (L E) t
  nonneg t x := by
    rw [p_prod E t]
    exact StageMoments.nonneg_stageProduct (F E) (L E) t x
  normalized t := by
    rw [p_prod E t]
    exact StageMoments.coeff_zero_stageProduct (sep E) (F E).normalized t
  radius_tendsto := (D_strict E).tendsto_atTop
  coeff_on_radius := fsCoeff_eq E

theorem zygmund_law : Zygmund (law E) :=
  (approximation E).zygmund (B := E.b 0) fun k =>
    (under_envelope E k).trans (E.decreasing (Nat.zero_le k))

theorem littleZygmund_law (hb : Tendsto E.b atTop (𝓝 0)) : LittleZygmund (law E) :=
  (approximation E).littleZygmund (squeeze_zero (blockSum_nonneg (law E)) (under_envelope E) hb)

theorem squareEnergy_tendsto_atTop :
    Tendsto (fun N : ℕ => ∑ j ∈ Finset.range N, Paper.positiveCoeff (law E) j ^ 2) atTop atTop :=
  (not_summable_iff_tendsto_nat_atTop_of_nonneg
    (fun j : ℕ => sq_nonneg (Paper.positiveCoeff (law E) j))).mp (nonsummable E)

end Holland.Counterexample.Envelope

namespace Holland.Paper

open Counterexample

/-- Proposition 5.5. A single singular probability respects the envelope at every
block, has divergent positive-frequency square energy, and is little Zygmund
whenever the envelope tends to zero. -/
theorem proposition_5_5 (b : ℕ → ℝ) (hmono : Antitone b) (hb : ∀ k, 0 ≤ b k)
    (hdiv : ¬ Summable (fun k : ℕ => b k / ((k : ℝ) + 1))) :
    ∃ ν : ProbabilityMeasure Torus,
      EvenMeasure ν ∧ (ν : Measure Torus).MutuallySingular haar ∧
      NullSingletonClass (ν : Measure Torus) ∧ NonnegCoefficients ν ∧
      Tendsto (fun N : ℕ => ∑ j ∈ Finset.range N, positiveCoeff ν j ^ 2) atTop atTop ∧
      (∀ k, blockSum ν k ≤ b k) ∧ Zygmund ν ∧
      (Tendsto b atTop (𝓝 0) → LittleZygmund ν) := by
  let E : Envelope.Data := ⟨b, hmono, hb, hdiv⟩
  exact ⟨Envelope.law E, Envelope.even E, Envelope.singular E, Envelope.nullSingleton E,
    Envelope.nonnegative E, Envelope.squareEnergy_tendsto_atTop E, Envelope.under_envelope E,
    Envelope.zygmund_law E, Envelope.littleZygmund_law E⟩

end Holland.Paper
