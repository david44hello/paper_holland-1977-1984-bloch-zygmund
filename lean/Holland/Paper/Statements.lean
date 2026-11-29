-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Holland.Estimates.LocalWeak
public import Holland.Estimates.LogLayer
public import Holland.Estimates.PartialGrowth
public import Holland.Counterexample.Complete
public import Holland.Counterexample.EnvelopeWitness
public import Holland.Estimates.EnvelopeUpper
public import Holland.Estimates.BlochPowers
public import Holland.Estimates.CubicNormalization
public import Holland.Counterexample.EndpointWeighted

/-! # Checked claims of the focused paper -/

public section
namespace Holland.Paper

/-- Theorem 1.1. One probability measure witnesses all three conclusions. -/
theorem theorem_1_1 : Counterexample := Holland.Counterexample.Construction.counterexample

/-- Theorem 1.2(i), with the original real part at the origin and the constant 48. -/
alias theorem_1_2_i := Estimates.quartic_coefficients

/-- Theorem 1.2(ii), for arbitrary complex Taylor coefficients and every real q>3. -/
alias theorem_1_2_ii := Estimates.power_coefficients

/-- Theorem 1.2(iii), including the case of zero Bloch seminorm. -/
theorem theorem_1_2_iii {F : ℂ → ℂ} {a : ℕ → ℂ} (hF : Bloch F) (ht : HasTaylorCoefficients F a)
    (hp : ∀ z ∈ disc, 0 < (F z).re) {ε : ℝ} (hε : 0 < ε) :
    let M := blochSemi F
    let u := (F 0).re
    let term (j : ℕ) := ‖a (j+1)‖^3 /
      (1+Real.log (1+M/(2*u)*Real.log (16*((j:ℝ)+1))))^(1+ε)
    Summable term ∧ (∑' j,term j) ≤ 64*Real.exp (3/2)*(1+ε)/ε*M*u^2 := by
  apply Estimates.cubic_coefficients_of_green _ hF ht hp hε
  intro G hG hg h0 hM ε hε
  obtain ⟨hi,hw⟩ := Holland.Counterexample.Endpoint.weighted_energy hG hg h0 hM hε
  exact ⟨hi, hw.le⟩

/-- All three parts of Theorem 1.2 for arbitrary complex Taylor coefficients. -/
theorem theorem_1_2 : BlochCoefficientBounds := by
  intro F a hF ht hp
  exact ⟨theorem_1_2_i hF ht hp,fun _ hq => theorem_1_2_ii hF ht hp hq,
    fun _ hε => theorem_1_2_iii hF ht hp hε⟩

/-- Proposition 5.1 and Theorem 1.3(i), including the finite-index strict inequality.
The statement uses Fourier coefficients of the actual probability measure. -/
theorem theorem_1_3_i : LocalWeak := Estimates.localWeak

/-- The first estimate of Theorem 1.3(ii) and Corollary 5.2. -/
theorem theorem_1_3_ii_power (μ : MeasureTheory.Measure Torus)
    [MeasureTheory.IsProbabilityMeasure μ] (hb : BddAbove (Set.range (blockSum μ)))
    (q : ℝ) (hq : 2 < q) :
    Summable (fun i => positiveCoeff μ i ^ q) ∧
      ∑' i, positiveCoeff μ i ^ q ≤ 56*q/(q-2)*blockSup μ*(min 1 (blockSup μ))^(q-2) :=
  Estimates.global_power_of_local theorem_1_3_i μ hb q hq

/-- Theorem 1.3(ii) and Corollary 5.2, including the logarithmic endpoint. -/
theorem theorem_1_3_ii : GlobalSums := Estimates.globalSums_of_local theorem_1_3_i

/-- Theorem 1.3(iii) and Proposition 5.4(a), with both growth conclusions. -/
theorem theorem_1_3_iii : PartialGrowth := Estimates.partialGrowth_of_local theorem_1_3_i

/-- Theorem 1.3(iv). The criterion quantifies over every eligible probability for a fixed envelope. -/
theorem theorem_1_3_iv : EnvelopeCriterion := by
  intro b hd hb _
  refine ⟨Holland.Counterexample.Envelope.harmonic_of_forcing b hd hb, ?_⟩
  intro hs μ hμ _ hm
  letI := hμ
  exact Estimates.envelope_forces_square theorem_1_3_i b hd hb hs μ hm

/-- All four parts of Theorem 1.3. -/
theorem theorem_1_3 : CriticalExponent :=
  ⟨theorem_1_3_i,theorem_1_3_ii,theorem_1_3_iii,theorem_1_3_iv⟩

end Holland.Paper
