-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Holland.Counterexample.Parameters
public import Holland.Counterexample.Moments
public import Holland.Counterexample.StageMoments

/-! # The concrete singular product measure and its stabilized Fourier coefficients -/

@[expose] public noncomputable section

namespace Holland.Counterexample.Construction

open MeasureTheory Filter
open scoped Topology

theorem L_pos (t : ℕ) : 0 < L t := by unfold L; positivity

theorem radius_eq_sum (t : ℕ) :
    (radius t : ℤ) = ∑ j ∈ Finset.range t, |L j| * (frequency (R j) : ℤ) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [radius_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ih,
      Finset.sum_range_succ, abs_of_pos (L_pos _)]
    rfl

def separation : StageMoments.Separation q L (fun j => |L j| * frequency (R j)) :=
  StageMoments.Separation.of_undilated (fun i => frequency (R i)) within_square (fun t => by
    rw [← radius_eq_sum]
    linarith [dilation_gap t, Int.natCast_nonneg (radius t)])

def factors : StageMoments.DensityFactors q :=
  StageMoments.densityFactors_lacunarySquare R (fun i => by have := size_ge_two i; omega)

theorem density_eq_product (t : ℕ) : density t = StageMoments.stageProduct q L t := by
  induction t with
  | zero => simp [density_zero,StageMoments.stageProduct]
  | succ t ih => simp only [density_succ, ih, StageMoments.stageProduct, Finset.prod_range_succ]

theorem within_density (t : ℕ) : Within (density t) (radius t) := by
  rw [density_eq_product, StageMoments.stageProduct, radius_eq_sum]
  exact StageMoments.within_prod (Finset.range t) (fun i _ => separation.within i)

theorem coeff_nonneg_density (t : ℕ) : Laurent.CoeffNonneg (density t) := by
  induction t with
  | zero =>
    intro n
    rw [density_zero, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split <;> norm_num
  | succ t ih =>
    intro n
    rw [density_succ, coeff_mul_dilate]
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (ih _) (coeffNonneg_lacunarySquare _ i))

theorem coeff_stable {t u : ℕ} (htu : t ≤ u) {n : ℤ} (hn : |n| ≤ (radius t : ℤ)) :
    (density u).coeff n = (density t).coeff n := by
  induction u, htu using Nat.le_induction with
  | base => rfl
  | succ m htm ih =>
    have hmd : (radius t : ℤ) ≤ radius m := by exact_mod_cast radius_strictMono.monotone htm
    have hs := coeff_at_translate (q m) (within_density m) (L_pos m)
      (show 2*(radius m:ℤ) < L m by linarith [dilation_gap m, Int.natCast_nonneg (radius m)])
      0 n (hn.trans hmd)
    rw [density_succ]
    simpa only [mul_zero, zero_add, factors.normalized, mul_one, ih] using hs

def μ : ProbabilityMeasure Torus := weakLimit (StageMoments.probability separation factors)

theorem even_measure : EvenMeasure μ :=
  even_weakLimit _ (fun n => Laurent.evenMeasure_densityMeasure _)

theorem singular_measure : (μ : Measure Torus).MutuallySingular haar :=
  StageMoments.mutuallySingular_weakLimit separation factors (fun i => by
    have h : 0 < R i := lt_of_lt_of_le (by decide : 0 < 2) (size_ge_two i)
    exact ⟨square_second_ge_seven_fourths h (harmonic_ge_four i),
      by simpa [q, Nat.factorial] using square_moment_upper (k := 2) h (by decide)⟩)
    (fun i => square_third_le_six (by have := size_ge_two i; omega))

theorem fsCoeff_on_radius (t : ℕ) (n : ℤ) (hn : |n| ≤ (radius t : ℤ)) :
    fsCoeff μ n = ((density t).coeff n : ℂ) := by
  apply fsCoeff_weakLimit
  filter_upwards [eventually_ge_atTop t] with u hu
  change fsCoeff (Laurent.densityMeasure _) n = _
  rw [Laurent.fsCoeff_densityMeasure (StageMoments.even_stageProduct factors L u)
    (StageMoments.nonneg_stageProduct factors L u), ← density_eq_product, coeff_stable hu hn]

theorem nonnegative_coefficients : NonnegCoefficients μ := by
  intro n
  have h := radius_strictMono.id_le n.natAbs
  have hn : |n| ≤ (radius n.natAbs : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast h
  rw [fsCoeff_on_radius _ _ hn]
  exact ⟨Complex.ofReal_im _, coeff_nonneg_density _ _⟩

end Holland.Counterexample.Construction
