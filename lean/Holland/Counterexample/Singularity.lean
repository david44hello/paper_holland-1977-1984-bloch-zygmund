-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Holland.Defs.Basic
public import Mathlib.MeasureTheory.Measure.MutuallySingular
public import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Tactic

/-! # Singularity from separation of the first moments

For each fixed positive tolerance, Chebyshev bounds the probabilities of
deviations of the dyadic means by a geometric series. Borel–Cantelli applied
at countably many tolerances gives almost sure convergence after centering.
The set where the uncentered means converge to one separates the two laws.
-/

@[expose] public noncomputable section

namespace Holland.Counterexample

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The second-moment data for a single law. The mixed moments are written
as integrals so that finite-product identities can be used directly. -/
structure SequenceMoments (ν : Measure Ω) (X : ℕ → Ω → ℝ) (C : ℝ) : Prop where
  memLp_two : ∀ i, MemLp (X i) 2 ν
  second_le : ∀ i, (∫ x, X i x ^ 2 ∂ν) ≤ C
  mixed_eq : ∀ i j, i ≠ j → (∫ x, X i x * X j x ∂ν) =
    (∫ x, X i x ∂ν) * (∫ x, X j x ∂ν)

/-- The average of the first `2 ^ k` factors, indexed starting at zero. -/
def dyadicMean (X : ℕ → Ω → ℝ) (k : ℕ) (x : Ω) : ℝ :=
  (1 / 2 : ℝ) ^ k * ∑ i ∈ Finset.range (2 ^ k), X i x

private theorem dyadic_weight_sum_const (k : ℕ) (a : ℝ) :
    (1 / 2 : ℝ) ^ k * (∑ _i ∈ Finset.range (2 ^ k), a) = a := by
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
    Nat.cast_pow, Nat.cast_ofNat, ← mul_pow]
  norm_num

variable {ν : Measure Ω} {X : ℕ → Ω → ℝ} {C : ℝ}

theorem measurable_dyadicMean (hX : ∀ i, Measurable (X i)) (k : ℕ) :
    Measurable (dyadicMean X k) :=
  ((Finset.range (2 ^ k)).measurable_fun_sum (fun i _ ↦ hX i)).const_mul ((1 / 2 : ℝ) ^ k)

theorem memLp_dyadicMean (hX : ∀ i, MemLp (X i) 2 ν) (k : ℕ) :
    MemLp (dyadicMean X k) 2 ν :=
  (memLp_finsetSum (Finset.range (2 ^ k)) (fun i _ ↦ hX i)).const_mul ((1 / 2 : ℝ) ^ k)

variable [IsProbabilityMeasure ν]

theorem integral_dyadicMean (hX : ∀ i, MemLp (X i) 2 ν) (k : ℕ) :
    (∫ x, dyadicMean X k x ∂ν) =
      (1 / 2 : ℝ) ^ k * ∑ i ∈ Finset.range (2 ^ k), ∫ x, X i x ∂ν := by
  unfold dyadicMean
  rw [integral_const_mul, integral_finsetSum _ (fun i _ ↦ (hX i).integrable one_le_two)]

/-- Only diagonal terms survive in the covariance expansion. -/
theorem variance_sum_of_sequenceMoments (h : SequenceMoments ν X C) (s : Finset ℕ) :
    variance (fun x ↦ ∑ i ∈ s, X i x) ν = ∑ i ∈ s, variance (X i) ν := by
  rw [variance_fun_sum' (fun i _ ↦ h.memLp_two i)]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [← covariance_self (h.memLp_two i).aemeasurable]
  refine Finset.sum_eq_single_of_mem i hi fun j _ hji ↦ ?_
  rw [covariance_eq_sub (h.memLp_two i) (h.memLp_two j)]
  exact sub_eq_zero.mpr (h.mixed_eq i j hji.symm)

theorem variance_dyadicMean_le (h : SequenceMoments ν X C) (k : ℕ) :
    variance (dyadicMean X k) ν ≤ C * (1 / 2 : ℝ) ^ k := by
  unfold dyadicMean
  rw [variance_const_mul, variance_sum_of_sequenceMoments h]
  calc
    _ ≤ ((1 / 2 : ℝ) ^ k) ^ 2 * ∑ _i ∈ Finset.range (2 ^ k), C := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      exact Finset.sum_le_sum fun i _ ↦
        (variance_le_expectation_sq (h.memLp_two i).aestronglyMeasurable).trans (h.second_le i)
    _ = C * (1 / 2 : ℝ) ^ k := by
      rw [sq, mul_assoc, dyadic_weight_sum_const, mul_comm]

/-- Chebyshev and the first Borel–Cantelli lemma at a fixed tolerance. -/
theorem ae_eventually_dyadicMean_sub_lt (h : SequenceMoments ν X C) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ x ∂ν, ∀ᶠ k in atTop, |dyadicMean X k x - ∫ y, dyadicMean X k y ∂ν| < ε := by
  let bad (k : ℕ) : Set Ω := {x | ε ≤ |dyadicMean X k x - ∫ y, dyadicMean X k y ∂ν|}
  have hprob (k : ℕ) : ν (bad k) ≤ ENNReal.ofReal ((C / ε ^ 2) * (1 / 2 : ℝ) ^ k) := by
    refine (meas_ge_le_variance_div_sq (memLp_dyadicMean h.memLp_two k) hε).trans ?_
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ (C * (1 / 2 : ℝ) ^ k) / ε ^ 2 :=
        div_le_div_of_nonneg_right (variance_dyadicMean_le h k) (sq_nonneg ε)
      _ = _ := by ring
  have hseries : Summable (fun k : ℕ ↦ (C / ε ^ 2) * (1 / 2 : ℝ) ^ k) :=
    summable_geometric_two.mul_left _
  have hfinite : (∑' k, ν (bad k)) < ⊤ := calc
    _ ≤ ∑' k : ℕ, ENNReal.ofReal ((C / ε ^ 2) * (1 / 2 : ℝ) ^ k) := tsum_le_tsum hprob
    _ < ⊤ := hseries.tsum_ofReal_lt_top
  have hbc := ae_eventually_notMem (μ := ν) (s := bad) hfinite.ne
  change ∀ᵐ x ∂ν, ∀ᶠ k in atTop, ¬ ε ≤ |dyadicMean X k x - ∫ y, dyadicMean X k y ∂ν| at hbc
  simpa only [not_le] using hbc

theorem ae_tendsto_dyadicMean_sub (h : SequenceMoments ν X C) :
    ∀ᵐ x ∂ν, Tendsto (fun k ↦ dyadicMean X k x - ∫ y, dyadicMean X k y ∂ν) atTop (𝓝 0) := by
  have ht (n : ℕ) := ae_eventually_dyadicMean_sub_lt h (ε := 1 / ((n : ℝ) + 1)) (by positivity)
  filter_upwards [ae_all_iff.2 ht] with x hx
  apply Metric.nhds_basis_ball_inv_nat_succ.tendsto_right_iff.mpr
  intro n _
  simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hx n

/-- Almost sure convergence to one under `m` separates it from a law under
which every first moment is at least `7 / 4`. The bounds may differ by law. -/
theorem mutuallySingular_of_separatedMoments {m μ : Measure Ω}
    [IsProbabilityMeasure m] [IsProbabilityMeasure μ] {Cm Cμ : ℝ}
    (hX : ∀ i, Measurable (X i)) (hm : SequenceMoments m X Cm) (hμ : SequenceMoments μ X Cμ)
    (hm₁ : ∀ i, (∫ x, X i x ∂m) = 1) (hμ₁ : ∀ i, (7 / 4 : ℝ) ≤ ∫ x, X i x ∂μ) :
    μ.MutuallySingular m := by
  have hmean (k : ℕ) : (∫ x, dyadicMean X k x ∂m) = 1 := by
    rw [integral_dyadicMean hm.memLp_two]
    simpa only [hm₁] using dyadic_weight_sum_const k 1
  have hlow (k : ℕ) : (7 / 4 : ℝ) ≤ ∫ x, dyadicMean X k x ∂μ := by
    rw [integral_dyadicMean hμ.memLp_two]
    calc
      (7 / 4 : ℝ) = (1 / 2 : ℝ) ^ k * ∑ _i ∈ Finset.range (2 ^ k), (7 / 4 : ℝ) :=
        (dyadic_weight_sum_const k _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hμ₁ i) (by positivity)
  let S : Set Ω := {x | Tendsto (fun k ↦ dyadicMean X k x) atTop (𝓝 1)}
  refine ⟨S, measurableSet_tendsto _ (measurable_dyadicMean hX), ?_, ?_⟩
  · apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [ae_eventually_dyadicMean_sub_lt hμ (ε := 1 / 4) (by norm_num)] with x hx
    intro hxS
    change Tendsto (fun k ↦ dyadicMean X k x) atTop (𝓝 1) at hxS
    have hlt : ∀ᶠ k in atTop, dyadicMean X k x < (3 / 2 : ℝ) :=
      hxS.eventually_lt_const (by norm_num)
    obtain ⟨k, hk, hclose⟩ := (hlt.and hx).exists
    linarith [(abs_lt.mp hclose).1, hlow k]
  · apply mem_ae_iff.mp
    change ∀ᵐ x ∂m, Tendsto (fun k ↦ dyadicMean X k x) atTop (𝓝 1)
    filter_upwards [ae_tendsto_dyadicMean_sub hm] with x hx
    simpa only [hmean, sub_add_cancel, zero_add] using hx.add (tendsto_const_nhds (x := (1 : ℝ)))

/-- Apply Step 4 directly to the continuous torus factors. The tests under
the product limit are the first moment, the square and the off-diagonal
product. Their right-hand sides use only Haar moments of individual factors. -/
theorem mutuallySingular_haar_of_productMoments (μ : Measure Torus) [IsProbabilityMeasure μ]
    (X : ℕ → Torus → ℝ) (hX : ∀ i, Continuous (X i))
    (hm₁ : ∀ i, (∫ x, X i x ∂haar) = 1)
    (hm₂ : ∀ i, (7 / 4 : ℝ) ≤ (∫ x, X i x ^ 2 ∂haar) ∧ (∫ x, X i x ^ 2 ∂haar) ≤ 2)
    (hm₃ : ∀ i, (∫ x, X i x ^ 3 ∂haar) ≤ 6)
    (hmix : ∀ i j, i ≠ j → (∫ x, X i x * X j x ∂haar) = 1)
    (hμ₁ : ∀ i, (∫ x, X i x ∂μ) = ∫ x, X i x ^ 2 ∂haar)
    (hμ₂ : ∀ i, (∫ x, X i x ^ 2 ∂μ) = ∫ x, X i x ^ 3 ∂haar)
    (hμmix : ∀ i j, i ≠ j → (∫ x, X i x * X j x ∂μ) =
      (∫ x, X i x ^ 2 ∂haar) * (∫ x, X j x ^ 2 ∂haar)) :
    μ.MutuallySingular haar := by
  letI : IsProbabilityMeasure haar := by
    unfold haar
    infer_instance
  refine mutuallySingular_of_separatedMoments (Cm := 2) (Cμ := 6)
    (fun i ↦ (hX i).measurable) ⟨?_, ?_, ?_⟩ ⟨?_, ?_, ?_⟩ hm₁ ?_
  · exact fun i ↦ (hX i).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  · exact fun i ↦ (hm₂ i).2
  · intro i j hij
    rw [hmix i j hij, hm₁ i, hm₁ j, one_mul]
  · exact fun i ↦ (hX i).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  · intro i
    rw [hμ₂ i]
    exact hm₃ i
  · intro i j hij
    rw [hμmix i j hij, hμ₁ i, hμ₁ j]
  · intro i
    rw [hμ₁ i]
    exact (hm₂ i).1

end Holland.Counterexample
