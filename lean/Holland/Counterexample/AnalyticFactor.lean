-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Holland.Counterexample.BlockLimit
public import Holland.Counterexample.WitnessEnergy
import Mathlib.Tactic

/-! # Analytic factors of the finite square products -/

@[expose] public noncomputable section

namespace Holland.Counterexample.AnalyticFactor

open MeasureTheory Filter
open Construction

/-- Finite Fourier support in the nonnegative half-line. -/
def Analytic (p : Spectrum) := ∀ n ∈ p.coeff.support, 0 ≤ n

theorem autocorrelation_mul_dilate (p q : Spectrum) (d : ℤ) :
    Laurent.autocorrelation (p * dilate d q) =
      Laurent.autocorrelation p * dilate d (Laurent.autocorrelation q) := by
  simp only [Laurent.autocorrelation, map_mul, StageMoments.invert_dilate]
  ring

theorem freq_coeff (r : ℕ) (n : ℤ) :
    (lacunaryAnalytic r).coeff n =
      ∑ j ∈ Finset.range r, if (frequency j : ℤ) = n then amplitude r j else 0 := by
  simp only [lacunaryAnalytic, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

theorem freq_mem {r : ℕ} {n : ℤ} (hn : n ∈ (lacunaryAnalytic r).coeff.support) :
    ∃ j < r, (frequency j : ℤ) = n := by
  by_contra! h
  apply Finsupp.mem_support_iff.mp hn
  rw [freq_coeff]
  exact Finset.sum_eq_zero fun j hj => ite_eq_right (h j (Finset.mem_range.mp hj))

theorem freq_nonnegative (r : ℕ) : Laurent.CoeffNonneg (lacunaryAnalytic r) := by
  intro n
  rw [freq_coeff]
  apply Finset.sum_nonneg
  intro i _
  split
  · unfold amplitude
    positivity
  · rfl

theorem extension_nonnegative {p : Spectrum} (hp : Laurent.CoeffNonneg p) (d : ℤ) (r : ℕ) :
    Laurent.CoeffNonneg (p * dilate d (lacunaryAnalytic r)) := by
  intro n
  rw [coeff_mul_dilate]
  exact Finset.sum_nonneg fun j _ => mul_nonneg (hp _) (freq_nonnegative r _)

theorem extension_positive {p : Spectrum} (hp : Analytic p) {d : ℤ} (hd : 0 < d) (r : ℕ)
    (n : ℤ) (hn : n ∈ (p * dilate d (lacunaryAnalytic r)).coeff.support) : 0 < n := by
  by_contra! h
  apply Finsupp.mem_support_iff.mp hn
  rw [coeff_mul_dilate]
  apply Finset.sum_eq_zero
  intro i hi
  obtain ⟨j, _, rfl⟩ := freq_mem hi
  have hpos : 0 < d * (frequency j : ℤ) := mul_pos hd (by unfold frequency; positivity)
  suffices hzero : p.coeff (n - d * (frequency j : ℤ)) = 0 by rw [hzero, zero_mul]
  by_contra hne
  have := hp _ (Finsupp.mem_support_iff.mpr hne)
  omega

def stage (t : ℕ) : Spectrum := ∏ j ∈ Finset.range t, dilate (L j) (lacunaryAnalytic (R j))

theorem stage_square (t : ℕ) : Laurent.autocorrelation (stage t) = density t := by
  induction t with
  | zero => simp [stage, Laurent.autocorrelation, density_zero]
  | succ t ih =>
    rw [stage, Finset.prod_range_succ, autocorrelation_mul_dilate, ← stage, ih, density_succ]
    rfl

theorem stage_nonnegative (t : ℕ) : Laurent.CoeffNonneg (stage t) := by
  induction t with
  | zero => change Laurent.CoeffNonneg 1; exact coeff_nonneg_density 0
  | succ t ih => simpa only [stage, Finset.prod_range_succ] using extension_nonnegative ih (L t) (R t)

theorem stage_analytic (t : ℕ) : Analytic (stage t) := by
  induction t with
  | zero =>
    intro n hn
    change n ∈ (1 : Spectrum).coeff.support at hn
    have hd := StageMoments.within_one n hn
    obtain ⟨h, _⟩ := abs_le.mp hd
    omega
  | succ t ih =>
    intro n hn
    apply (extension_positive ih (L_pos t) (R t) n _).le
    simpa only [stage, Finset.prod_range_succ] using hn

theorem square_integral (p : Spectrum) :
    (∫ t, ‖Laurent.eval p t‖ ^ 2 ∂haar) = (Laurent.autocorrelation p).coeff 0 := by
  apply Complex.ofReal_inj.mp
  rw [← integral_complex_ofReal, ← Laurent.integral_eval]
  simp only [Laurent.eval_autocorrelation]

theorem fourth_integral (p : Spectrum) :
    (∫ t, ‖Laurent.eval p t‖ ^ 4 ∂haar) = ((Laurent.autocorrelation p)^2).coeff 0 := by
  apply Complex.ofReal_inj.mp
  rw [← integral_complex_ofReal, ← Laurent.integral_eval]
  simp only [Laurent.eval_pow, Laurent.eval_autocorrelation, Complex.ofReal_pow]
  congr 1
  funext t
  ring

theorem stage_unit (t : ℕ) : (∫ x, ‖Laurent.eval (stage t) x‖^2 ∂haar) = 1 := by
  rw [square_integral, stage_square, density_eq_product]
  exact StageMoments.coeff_zero_stageProduct separation factors.normalized t

theorem stage_fourth (t : ℕ) : (7/4 : ℝ)^t ≤ ∫ x, ‖Laurent.eval (stage t) x‖^4 ∂haar := by
  rw [fourth_integral, stage_square]
  exact density_sq_growth t

theorem stage_blocks (t k : ℕ) : spectrumBlockSum (Laurent.autocorrelation (stage t)) k ≤ 1 := by
  rw [stage_square]
  have h : radius 0 < 2^k := by change 0 < (2:ℕ)^k; positivity
  simpa using density_block_tail_le (s := 0) (t := t) (Nat.zero_le t) h

end Holland.Counterexample.AnalyticFactor
