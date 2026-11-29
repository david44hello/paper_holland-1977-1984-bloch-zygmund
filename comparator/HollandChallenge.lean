-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module
public import Holland.Counterexample.Witness
public import Holland.Paper.Claims
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Comparator challenge for concrete Holland targets. Proof holes belong
only to this statement-side file. -/

public noncomputable section
namespace Holland

open MeasureTheory Filter
open scoped Topology

theorem Paper.theorem_1_2_i {F : ℂ → ℂ} {a : ℕ → ℂ} (hF : Bloch F)
    (ht : HasTaylorCoefficients F a) (hp : ∀ z ∈ disc, 0 < (F z).re) :
    Summable (fun n : ℕ => ‖a (n+1)‖^4) ∧
      (∑' n : ℕ, ‖a (n+1)‖^4) ≤ 48 * (blochSemi F)^2 * (F 0).re^2 := by sorry

theorem Paper.theorem_1_2_ii {F : ℂ → ℂ} {a : ℕ → ℂ} (hF : Bloch F)
    (ht : HasTaylorCoefficients F a) (hp : ∀ z ∈ disc, 0 < (F z).re) {q : ℝ} (hq : 3 < q) :
    Summable (fun n : ℕ => ‖a (n+1)‖^q) ∧
      (∑' n : ℕ, ‖a (n+1)‖^q) ≤ 2 * (q-1)^2 / (q-3) * (2 * Real.sqrt (Real.exp 1))^q *
        (blochSemi F)^(q-2) * (F 0).re^2 := by sorry

theorem Paper.theorem_1_2_iii {F : ℂ → ℂ} {a : ℕ → ℂ} (hF : Bloch F)
    (ht : HasTaylorCoefficients F a) (hp : ∀ z ∈ disc, 0 < (F z).re) {ε : ℝ} (hε : 0 < ε) :
    let M := blochSemi F
    let u := (F 0).re
    let term (j : ℕ) := ‖a (j+1)‖^3 /
      (1 + Real.log (1 + M / (2*u) * Real.log (16*((j : ℝ)+1))))^(1+ε)
    Summable term ∧ (∑' j, term j) ≤ 64 * Real.exp (3/2) * (1+ε) / ε * M * u^2 := by sorry

theorem Paper.theorem_1_2 : Paper.BlochCoefficientBounds := by sorry

theorem Paper.theorem_1_3_i : Paper.LocalWeak := by sorry

theorem Paper.theorem_1_3_ii : Paper.GlobalSums := by sorry

theorem Paper.theorem_1_3_iii : Paper.PartialGrowth := by sorry

theorem Paper.theorem_1_3_iv : Paper.EnvelopeCriterion := by sorry

theorem Paper.theorem_1_3 : Paper.CriticalExponent := by sorry

theorem Paper.proposition_5_5 (b : ℕ → ℝ) (hd : Antitone b) (hb : ∀ k, 0 ≤ b k)
    (divergent : ¬ Summable (fun k : ℕ => b k / ((k : ℝ) + 1))) :
    ∃ ν : ProbabilityMeasure Torus, EvenMeasure ν ∧ (ν : Measure Torus).MutuallySingular haar ∧
      NullSingletonClass (ν : Measure Torus) ∧ NonnegCoefficients ν ∧
      Tendsto (fun N : ℕ => ∑ j ∈ Finset.range N, Paper.positiveCoeff ν j ^ 2) atTop atTop ∧
      (∀ k, blockSum ν k ≤ b k) ∧ Zygmund ν ∧
      (Tendsto b atTop (𝓝 0) → LittleZygmund ν) := by sorry

theorem Estimates.Interpolation.hausdorff_young (f : C(Torus, ℂ)) {q : ℝ} (hq : 2 < q) :
    Summable (fun n : ℤ => ‖fourierCoeff (T := (1 : ℝ)) f n‖ ^ q) ∧
      (∑' n : ℤ, ‖fourierCoeff (T := (1 : ℝ)) f n‖ ^ q) ≤
        (∫ x, ‖f x‖ ^ (q / (q - 1)) ∂haar) ^ (q - 1) := by sorry

theorem Estimates.radial_circle_bound {F : ℂ → ℂ} {a : ℕ → ℂ} (hF : Bloch F)
    (ht : HasTaylorCoefficients F a) (hp : ∀ z ∈ disc, 0 < (F z).re) (h0 : (F 0).re = 1)
    {r q : ℝ} (hr : r ∈ Set.Ico 0 1) (hq : 3 ≤ q) (s : Finset ℕ) :
    ∑ n ∈ s, (((n : ℝ) + 1)^q * ‖a (n+1)‖^q * r^(q*n)) ≤
      (blochSemi F / (1-r^2))^(q-2) *
        ∫ x : Torus, ‖deriv F ((r : ℂ) * fourier 1 x)‖^2 /
          (F ((r : ℂ) * fourier 1 x)).re^(2-2/(q-1)) ∂haar := by sorry

theorem Estimates.radial_circle_series {F : ℂ → ℂ} {a : ℕ → ℂ} (hF : Bloch F)
    (ht : HasTaylorCoefficients F a) (hp : ∀ z ∈ disc, 0 < (F z).re) (h0 : (F 0).re = 1)
    {r q : ℝ} (hr : r ∈ Set.Ico 0 1) (hq : 3 ≤ q) :
    let term (n : ℕ) := ((n : ℝ) + 1)^q * ‖a (n+1)‖^q * r^(q*n)
    Summable term ∧ (∑' n, term n) ≤ (blochSemi F / (1-r^2))^(q-2) *
      ∫ x : Torus, ‖deriv F ((r : ℂ) * fourier 1 x)‖^2 /
        (F ((r : ℂ) * fourier 1 x)).re^(2-2/(q-1)) ∂haar := by sorry

@[expose] def Estimates.radialDensity (x q t : ℝ) :=
  t^(q*(x-1)/2) * (1-t)^(q-2) * Real.log (1/t)

@[expose] def Estimates.radialMoment (x q : ℝ) :=
  x^q/4 * ∫ t in (0 : ℝ)..1, Estimates.radialDensity x q t

theorem Estimates.radialMoment_gt {x q : ℝ} (hx : 1 ≤ x) (hq : 3 ≤ q) :
    1 / (4 * (2 * Real.sqrt (Real.exp 1))^q) < Estimates.radialMoment x q := by sorry

theorem Estimates.envelope_forces_square (bound : Paper.LocalWeak) (b : ℕ → ℝ)
    (hd : Antitone b) (hb : ∀ k, 0 ≤ b k) (hs : Summable (fun k : ℕ => b k / ((k : ℝ) + 1)))
    (m : Measure Torus) [IsProbabilityMeasure m] (hm : ∀ k, blockSum m k ≤ b k) :
    Summable (fun n : ℤ => ‖fsCoeff m n‖ ^ 2) := by sorry

namespace Counterexample

@[expose] def Localization.arc (d : ℝ) : Set Torus :=
  ((↑) : ℝ → Torus) '' Set.Icc (-d) d

theorem Localization.exists_localized {δ : ℝ} (hδ : 0 < δ) (hπ : δ < Real.pi) :
    ∃ ν : Measure Torus, IsProbabilityMeasure ν ∧ EvenMeasure ν ∧ ν.MutuallySingular haar ∧
      NullSingletonClass ν ∧ ν.support = Localization.arc (δ / (2 * Real.pi)) ∧
      NonnegCoefficients ν ∧ (∀ n : ℤ, 0 < (fsCoeff ν n).re) ∧ LittleZygmund ν ∧
      ¬ Summable (fun j => Paper.positiveCoeff ν j ^ 2) := by sorry

theorem BlochConverse.bloch_iff (m : Measure Torus) [IsProbabilityMeasure m]
    (hc : NonnegCoefficients m) :
    Bloch (herglotz m) ↔ BddAbove (Set.range (blockSum m)) := by sorry

theorem BlochConverse.littleBloch_iff (m : Measure Torus) [IsProbabilityMeasure m]
    (hc : NonnegCoefficients m) :
    LittleBloch (herglotz m) ↔ Tendsto (blockSum m) atTop (𝓝 0) := by sorry

theorem BlochConverse.seminorm_bounds (m : Measure Torus) [IsProbabilityMeasure m]
    (hc : NonnegCoefficients m) (bounded : BddAbove (Set.range (blockSum m))) :
    (1 / 40) * blochSemi (herglotz m) ≤ Paper.blockSup m ∧
      Paper.blockSup m ≤ Real.exp 1 * blochSemi (herglotz m) := by sorry

theorem Envelope.harmonic_of_forcing (b : ℕ → ℝ) (hd : Antitone b) (hb : ∀ k, 0 ≤ b k)
    (forcing : ∀ m : Measure Torus, IsProbabilityMeasure m → NonnegCoefficients m →
      (∀ k, blockSum m k ≤ b k) → Summable (fun n : ℤ => ‖fsCoeff m n‖ ^ 2)) :
    Summable (fun k : ℕ => b k / ((k : ℝ) + 1)) := by sorry

theorem littleBloch_of_block_decay (m : Measure Torus) [IsProbabilityMeasure m]
    {B : ℝ} (hb : ∀ k, blockSum m k ≤ B) (ht : Tendsto (blockSum m) atTop (𝓝 0)) :
    LittleBloch (herglotz m) := by sorry

theorem probability_ext_fourier {m ν : ProbabilityMeasure Torus}
    (h : ∀ n : ℤ, fsCoeff m n = fsCoeff ν n) : m = ν := by sorry

theorem herglotz_re_pos (m : Measure Torus) [IsProbabilityMeasure m] {z : ℂ} (hz : z ∈ disc) :
    0 < (herglotz m z).re := by sorry

theorem herglotz_taylor (m : Measure Torus) [IsProbabilityMeasure m] :
    HasTaylorCoefficients (herglotz m) (fun n => if n = 0 then 1 else 2 * fsCoeff m n) := by sorry

namespace Construction

theorem support_measure : (μ : Measure Torus).support = Set.univ := by sorry

theorem tendsto_probabilities :
    Tendsto (StageMoments.probability separation factors) atTop (𝓝 μ) := by sorry

theorem blockSum_le_one (k : ℕ) : blockSum μ k ≤ 1 := by sorry

theorem tendsto_blockSum_zero : Tendsto (blockSum μ) atTop (𝓝 0) := by sorry

theorem nullSingleton_measure : NullSingletonClass (μ : Measure Torus) := by sorry

theorem not_summable_positiveCoeff_sq :
    ¬ Summable (fun j : ℕ => Paper.positiveCoeff μ j ^ 2) := by sorry

theorem measure_and_coefficients :
    ∃ m : Measure Torus, IsProbabilityMeasure m ∧ EvenMeasure m ∧ m.MutuallySingular haar ∧
      NullSingletonClass m ∧ NonnegCoefficients m ∧ fsCoeff m 0 = 1 ∧
      (∀ k, blockSum m k ≤ 1) ∧ Tendsto (blockSum m) atTop (𝓝 0) ∧
      (∀ z ∈ disc, 0 < (herglotz m z).re) ∧
      HasTaylorCoefficients (herglotz m) (fun n => if n = 0 then 1 else 2 * fsCoeff m n) ∧
      ¬ Summable (fun j : ℕ => Paper.positiveCoeff m j ^ 2) ∧
      ∀ q : ℝ, 2 < q → Summable (fun j : ℕ => Paper.positiveCoeff m j ^ q) := by sorry

end Construction
end Counterexample
end Holland
