-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Holland.Counterexample.WitnessEnergy
public import Holland.Counterexample.Herglotz
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Tactic

/-! # Radial square means and the Taylor coefficients

At each radius below one the boundary trace is a uniformly convergent
Fourier series supported on the nonnegative frequencies. Parseval on the
period-one circle bounds every finite coefficient sum. Passing to radius
one in a fixed finite sum gives the Hardy-space obstruction.
-/

@[expose] public noncomputable section

namespace Holland.Counterexample

open MeasureTheory Filter Set
open scoped Topology

private theorem radialPoint_norm {r : ℝ} (hr : 0 ≤ r) (t : Torus) :
    ‖(r : ℂ) * fourier 1 t‖ = r := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr,
    (show ‖fourier 1 t‖ = 1 from Circle.norm_coe _), mul_one]

private theorem radialPoint_mem {r : ℝ} (hr : r ∈ Ico 0 1) (t : Torus) :
    (r : ℂ) * fourier 1 t ∈ disc := by
  simpa only [disc, Metric.mem_ball, dist_zero_right, radialPoint_norm hr.1] using hr.2

private theorem fourier_nat_power (t : Torus) (n : ℕ) :
    fourier (n : ℤ) t = fourier 1 t ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, fourier_add, ih, pow_succ]

private theorem continuous_radialTrace {F : ℂ → ℂ} {a : ℕ → ℂ} {M r : ℝ}
    (hF : HasTaylorCoefficients F a) (ha : ∀ n, ‖a n‖ ≤ M) (hr : r ∈ Ico 0 1) :
    Continuous (fun t : Torus ↦ F ((r : ℂ) * fourier 1 t)) := by
  let term (n : ℕ) (t : Torus) := a n * ((r : ℂ) * fourier 1 t) ^ n
  have hsum (t : Torus) : HasSum (fun n ↦ term n t) (F ((r : ℂ) * fourier 1 t)) :=
    hF _ (radialPoint_mem hr t)
  rw [show (fun t : Torus ↦ F ((r : ℂ) * fourier 1 t)) = (fun t ↦ ∑' n, term n t) from
    funext fun t ↦ (hsum t).tsum_eq.symm]
  apply continuous_tsum (u := fun n : ℕ ↦ M * r ^ n)
  · intro n
    exact continuous_const.mul ((continuous_const.mul (fourier 1).continuous).pow n)
  · exact (summable_geometric_of_lt_one hr.1 hr.2).mul_left M
  · intro n t
    change ‖a n * ((r : ℂ) * fourier 1 t) ^ n‖ ≤ M * r ^ n
    rw [norm_mul, norm_pow, radialPoint_norm hr.1]
    exact mul_le_mul_of_nonneg_right (ha n) (pow_nonneg hr.1 _)

private def radialCoeff (a : ℕ → ℂ) (r : ℝ) : ℤ → ℂ
  | .ofNat n => a n * (r : ℂ) ^ n
  | .negSucc _ => 0

private theorem fourierCoeff_radialTrace {F : ℂ → ℂ} {a : ℕ → ℂ} {r : ℝ}
    (hF : HasTaylorCoefficients F a) (hr : r ∈ Ico 0 1) :
    fourierCoeff (fun t : Torus ↦ F ((r : ℂ) * fourier 1 t)) = radialCoeff a r := by
  apply fourierCoeff_eq_of_hasSum
  intro t
  let term (k : ℤ) := fourier k t • radialCoeff a r k
  have hp : HasSum (fun n : ℕ ↦ term n) (F ((r : ℂ) * fourier 1 t)) := by
    apply (hF _ (radialPoint_mem hr t)).congr_fun
    intro n
    change fourier (n : ℤ) t * (a n * (r : ℂ) ^ n) = a n * ((r : ℂ) * fourier 1 t) ^ n
    rw [fourier_nat_power t n, mul_pow]
    ac_rfl
  have hn : HasSum (fun n : ℕ ↦ term (-((n : ℤ) + 1))) 0 := by
    change HasSum (fun n : ℕ ↦ fourier (-((n : ℤ) + 1)) t • (0 : ℂ)) 0
    simp
  simpa only [add_zero] using HasSum.of_nat_of_neg_add_one (f := term) hp hn

theorem fourierCoeff_radialTrace_nat {F : ℂ → ℂ} {a : ℕ → ℂ} {r : ℝ}
    (hF : HasTaylorCoefficients F a) (hr : r ∈ Ico 0 1) (n : ℕ) :
    fourierCoeff (fun t : Torus => F ((r:ℂ)*fourier 1 t)) (n:ℤ) = a n*(r:ℂ)^n :=
  congrFun (fourierCoeff_radialTrace hF hr) (n:ℤ)

theorem parseval_continuous {g : Torus → ℂ} (hg : Continuous g) :
    HasSum (fun k : ℤ ↦ ‖fourierCoeff g k‖ ^ 2) (∫ t, ‖g t‖ ^ 2 ∂haar) := by
  have hm : MemLp g 2 (AddCircle.haarAddCircle : Measure Torus) :=
    hg.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h := hasSum_sq_fourierCoeff (hm.toLp g)
  have hi : (∫ t, ‖hm.toLp g t‖ ^ 2 ∂AddCircle.haarAddCircle) = ∫ t, ‖g t‖ ^ 2 ∂haar :=
    integral_congr_ae (hm.coeFn_toLp.mono fun _ ht ↦ congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) ht)
  rw [fourierCoeff_congr_ae hm.coeFn_toLp, hi] at h
  exact h

/-- The finite Bessel bound at a fixed radius, with the normalized Haar
integral used in the definition of `Paper.radialSquare`. -/
theorem sum_sq_le_radialSquare {F : ℂ → ℂ} {a : ℕ → ℂ} {M r : ℝ}
    (hF : HasTaylorCoefficients F a) (ha : ∀ n, ‖a n‖ ≤ M) (hr : r ∈ Ico 0 1)
    (s : Finset ℕ) :
    (∑ n ∈ s, (‖a n‖ * r ^ n) ^ 2) ≤ Paper.radialSquare F r := by
  let g (t : Torus) := F ((r : ℂ) * fourier 1 t)
  have hg : Continuous g := continuous_radialTrace hF ha hr
  have hcoeff : fourierCoeff g = radialCoeff a r := fourierCoeff_radialTrace hF hr
  have hsum := parseval_continuous hg
  let emb : ℕ ↪ ℤ := Nat.castEmbedding
  calc
    _ = ∑ k ∈ s.map emb, ‖fourierCoeff g k‖ ^ 2 := by
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      change (‖a n‖ * r ^ n) ^ 2 = ‖fourierCoeff g (n : ℤ)‖ ^ 2
      rw [hcoeff]
      change _ = ‖a n * (r : ℂ) ^ n‖ ^ 2
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr.1]
    _ ≤ ∑' k : ℤ, ‖fourierCoeff g k‖ ^ 2 := hsum.summable.sum_le_tsum _ (fun _ _ ↦ sq_nonneg _)
    _ = _ := hsum.tsum_eq

/-- Uniformly bounded radial square means imply square summability of
all Taylor coefficients, including the constant coefficient. -/
theorem summable_sq_of_bddAbove_radialSquare {F : ℂ → ℂ} {a : ℕ → ℂ} {M : ℝ}
    (hF : HasTaylorCoefficients F a) (ha : ∀ n, ‖a n‖ ≤ M)
    (hB : BddAbove (Paper.radialSquare F '' Ico 0 1)) :
    Summable (fun n ↦ ‖a n‖ ^ 2) := by
  obtain ⟨B, hB⟩ := hB
  apply summable_of_sum_range_le (c := B) (fun n ↦ sq_nonneg _)
  intro N
  let p (r : ℝ) := ∑ n ∈ Finset.range N, (‖a n‖ * r ^ n) ^ 2
  have hc : Continuous p := continuous_finsetSum _ fun n _ ↦
    (continuous_const.mul (continuous_id.pow n)).pow 2
  have hle : p 1 ≤ B := by
    apply le_of_tendsto (show Tendsto p (𝓝[<] (1 : ℝ)) (𝓝 (p 1)) from
      hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    filter_upwards [Ico_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r hr
    exact (sum_sq_le_radialSquare hF ha hr (Finset.range N)).trans (hB ⟨r, hr, rfl⟩)
  simpa [p] using hle

theorem summable_positiveCoeff_sq_of_herglotz_hardyTwo (μ : Measure Torus) [IsProbabilityMeasure μ]
    (h : Paper.HardyTwo (herglotz μ)) : Summable (fun j ↦ Paper.positiveCoeff μ j ^ 2) := by
  let a (n : ℕ) : ℂ := if n = 0 then 1 else 2 * fsCoeff μ n
  have hF : HasTaylorCoefficients (herglotz μ) a := herglotz_taylor μ
  have ha (n : ℕ) : ‖a n‖ ≤ 2 := by
    by_cases hn : n = 0
    · norm_num [a, hn]
    · simp only [a, hn, ite_false, norm_mul, Complex.norm_two]
      linarith [Estimates.norm_fsCoeff_le_one μ (n : ℤ)]
  have hs := summable_sq_of_bddAbove_radialSquare hF ha h.2
  have ht : Summable (fun j : ℕ ↦ ‖a (j + 1)‖ ^ 2) := (summable_nat_add_iff 1).mpr hs
  apply (ht.mul_left (1 / 4 : ℝ)).congr
  intro j
  simp only [a, Nat.add_one_ne_zero, ite_false, norm_mul, Complex.norm_two, Paper.positiveCoeff]
  ring

theorem Construction.not_hardyTwo_herglotz : ¬ Paper.HardyTwo (herglotz Construction.μ) :=
  fun h ↦ Construction.not_summable_positiveCoeff_sq
    (summable_positiveCoeff_sq_of_herglotz_hardyTwo Construction.μ h)

end Holland.Counterexample
