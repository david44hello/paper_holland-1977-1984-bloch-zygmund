-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Holland.Counterexample.StageMoments
public import Holland.Paper.Claims
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic

/-! # Energy of stabilized finite Fourier products -/

@[expose] public noncomputable section

namespace Holland.Counterexample.Energy

open MeasureTheory

/-- Splitting the integers at zero counts the unit mass once and every
positive Fourier norm twice. -/
theorem hasSum_int_sq (μ : Measure Torus) [IsProbabilityMeasure μ]
    (h : Summable (fun j ↦ Paper.positiveCoeff μ j ^ 2)) :
    HasSum (fun k : ℤ ↦ ‖fsCoeff μ k‖ ^ 2) (1 + 2 * ∑' j, Paper.positiveCoeff μ j ^ 2) := by
  let A := ∑' j, Paper.positiveCoeff μ j ^ 2
  have hp : HasSum (fun j : ℕ ↦ ‖fsCoeff μ ((j : ℤ) + 1)‖ ^ 2) A := by
    simpa only [A, Paper.positiveCoeff, Nat.cast_add, Nat.cast_one] using h.hasSum
  have hn : HasSum (fun j : ℕ ↦ ‖fsCoeff μ (-((j : ℤ) + 1))‖ ^ 2) A := by
    simpa only [Estimates.fsCoeff_neg, Complex.norm_conj] using hp
  have hz := HasSum.of_add_one_of_neg_add_one (f := fun k : ℤ ↦ ‖fsCoeff μ k‖ ^ 2) hp hn
  change HasSum _ (1 + 2 * A)
  convert hz using 1
  simp [fsCoeff_zero]
  ring

theorem coeff_zero_sq (p : Spectrum) (he : Laurent.CoeffEven p) :
    (p ^ 2).coeff 0 = ∑ k ∈ p.coeff.support, p.coeff k ^ 2 := by
  rw [sq, Laurent.coeff_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [zero_sub, he k, sq]

/-- The comparison uses stabilization only at the frequencies in the
finite support. Real coefficients can have either sign. -/
theorem coeff_zero_sq_le (μ : Measure Torus) [IsProbabilityMeasure μ] {p : Spectrum} {D : ℤ}
    (hw : Within p D) (he : Laurent.CoeffEven p)
    (hs : ∀ k : ℤ, |k| ≤ D → fsCoeff μ k = (p.coeff k : ℂ))
    (h : Summable (fun j ↦ Paper.positiveCoeff μ j ^ 2)) :
    (p ^ 2).coeff 0 ≤ 1 + 2 * ∑' j, Paper.positiveCoeff μ j ^ 2 := by
  have hz := hasSum_int_sq μ h
  calc
    (p ^ 2).coeff 0 = ∑ k ∈ p.coeff.support, ‖fsCoeff μ k‖ ^ 2 := by
      rw [coeff_zero_sq p he]
      exact Finset.sum_congr rfl fun k hk ↦ by
        rw [hs k (hw k hk), Complex.norm_real, Real.norm_eq_abs, sq_abs]
    _ ≤ ∑' k : ℤ, ‖fsCoeff μ k‖ ^ 2 :=
      hz.summable.sum_le_tsum _ (fun k _ ↦ sq_nonneg _)
    _ = _ := hz.tsum_eq

theorem not_summable_positiveCoeff_sq (μ : Measure Torus) [IsProbabilityMeasure μ]
    (p : ℕ → Spectrum) (D : ℕ → ℤ) (hw : ∀ t, Within (p t) (D t))
    (he : ∀ t, Laurent.CoeffEven (p t))
    (hs : ∀ t k, |k| ≤ D t → fsCoeff μ k = ((p t).coeff k : ℂ))
    (hg : ∀ t, (7 / 4 : ℝ) ^ t ≤ ((p t) ^ 2).coeff 0) :
    ¬ Summable (fun j ↦ Paper.positiveCoeff μ j ^ 2) := by
  intro h
  obtain ⟨t, ht⟩ := pow_unbounded_of_one_lt (1 + 2 * ∑' j, Paper.positiveCoeff μ j ^ 2)
    (by norm_num : (1 : ℝ) < 7 / 4)
  exact ht.not_ge ((hg t).trans (coeff_zero_sq_le μ (hw t) (he t) (hs t) h))

/-- The separated product supplies the growth input to
`not_summable_positiveCoeff_sq` from the individual second moments. -/
theorem stageProduct_sq_growth {q : ℕ → Spectrum} {L d : ℕ → ℤ}
    (H : StageMoments.Separation q L d) (hq : ∀ i, (7 / 4 : ℝ) ≤ ((q i) ^ 2).coeff 0) (t : ℕ) :
    (7 / 4 : ℝ) ^ t ≤ ((StageMoments.stageProduct q L t) ^ 2).coeff 0 := by
  calc
    (7 / 4 : ℝ) ^ t = ∏ _i ∈ Finset.range t, (7 / 4 : ℝ) := by
      rw [Finset.prod_const, Finset.card_range]
    _ ≤ ∏ i ∈ Finset.range t, ((q i) ^ 2).coeff 0 :=
      Finset.prod_le_prod₀ (fun _ _ ↦ by norm_num) (fun i _ ↦ hq i)
    _ = _ := by
      simpa only [StageMoments.stageProduct, Finset.prod_pow] using
        (StageMoments.coeff_prod_dilate_pow H (Finset.range t) (fun _ ↦ 2) (fun _ _ ↦ by decide)).symm

end Holland.Counterexample.Energy
