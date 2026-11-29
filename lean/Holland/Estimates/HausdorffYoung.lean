-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Holland.Estimates.FourierDuality
import Mathlib.Tactic

/-! # Hausdorff–Young for continuous traces on the normalized circle -/

@[expose] public noncomputable section
namespace Holland.Estimates.Interpolation
open MeasureTheory Complex
open scoped ComplexConjugate Classical

private def dualWeight (z : ℂ) (q : ℝ) : ℂ := conj z * ((‖z‖^(q-2) : ℝ):ℂ)

private theorem dual_product (z : ℂ) {q : ℝ} (hq : 2 < q) :
    z * dualWeight z q = ((‖z‖^q:ℝ):ℂ) := by
  have h : ‖z‖^2 * ‖z‖^(q-2) = ‖z‖^q := by
    calc
      _ = ‖z‖^(2:ℝ) * ‖z‖^(q-2) := by norm_cast
      _ = ‖z‖^((2:ℝ)+(q-2)) :=
        (Real.rpow_add' (norm_nonneg z) (by linarith : (2:ℝ)+(q-2)≠0)).symm
      _ = _ := by rw [show (2:ℝ)+(q-2)=q by ring]
  rw [dualWeight,← mul_assoc,Complex.mul_conj']
  exact_mod_cast h

private theorem norm_dual (z : ℂ) {q : ℝ} (hq : 2 < q) :
    ‖dualWeight z q‖ = ‖z‖^(q-1) := by
  rw [dualWeight,norm_mul,Complex.norm_conj, Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  rw [show q-1 = 1+(q-2) by ring, Real.rpow_add' (norm_nonneg _) (by linarith),Real.rpow_one]

theorem hausdorff_young_finset (f : C(Torus,ℂ)) (s : Finset ℤ) {q : ℝ} (hq : 2 < q) :
    ∑ k ∈ s, ‖fourierCoeff (T := (1:ℝ)) f k‖^q ≤ (∫ x, ‖f x‖^(q/(q-1)) ∂haar)^(q-1) := by
  let p := q/(q-1)
  have hq1 : 0 < q-1 := by linarith
  have hp : 1 < p := (lt_div_iff₀ hq1).mpr (by linarith)
  have hp2 : p < 2 := (div_lt_iff₀ hq1).mpr (by linarith)
  let c (k : ℤ) := fourierCoeff (T := (1:ℝ)) f k
  let v (k : ℤ) := dualWeight (c k) q
  let S := ∑ k ∈ s, ‖c k‖^q
  let A := ∫ x, ‖f x‖^p ∂haar
  have hS : 0 ≤ S := Finset.sum_nonneg fun k _ => Real.rpow_nonneg (norm_nonneg _) _
  have hA : 0 ≤ A := integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _
  have val : pairing s f v = (S:ℂ) := by
    unfold pairing S
    push_cast
    exact Finset.sum_congr rfl fun k _ => dual_product (c k) hq
  have mass : (∑ k ∈ s, ‖v k‖^p) = S := by
    apply Finset.sum_congr rfl
    intro k _
    rw [show ‖v k‖ = ‖c k‖^(q-1) from norm_dual _ hq, ← Real.rpow_mul (norm_nonneg _)]
    congr 1
    dsimp [p]
    field_simp
  have h := pairing_lp s f v hp hp2
  rw [val,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hS,mass] at h
  change S ≤ (A*S)^p⁻¹ at h
  change S ≤ A^(q-1)
  rcases hS.eq_or_lt with hz | hs
  · rw [← hz]
    exact Real.rpow_nonneg hA _
  have hh := (Real.le_rpow_inv_iff_of_pos hS (mul_nonneg hA hS) (by linarith : 0 < p)).mp h
  have hleft : S^(p-1) ≤ A := by
    rw [Real.rpow_sub_one hs.ne']
    exact (div_le_iff₀ hs).mpr hh
  have e : (p-1)⁻¹ = q-1 := by dsimp [p]; field_simp; ring
  rw [← e]
  exact (Real.le_rpow_inv_iff_of_pos hS hA (by linarith)).mpr hleft

theorem hausdorff_young (f : C(Torus,ℂ)) {q : ℝ} (hq : 2 < q) :
    Summable (fun k : ℤ => ‖fourierCoeff (T := (1:ℝ)) f k‖^q) ∧
    (∑' k : ℤ, ‖fourierCoeff (T := (1:ℝ)) f k‖^q) ≤ (∫ x, ‖f x‖^(q/(q-1)) ∂haar)^(q-1) := by
  have pos (k : ℤ) : 0 ≤ ‖fourierCoeff (T := (1:ℝ)) f k‖^q := Real.rpow_nonneg (norm_nonneg _) _
  exact ⟨summable_of_sum_le pos (fun s => hausdorff_young_finset f s hq),
    Real.tsum_le_of_sum_le pos (fun s => hausdorff_young_finset f s hq)⟩

end Holland.Estimates.Interpolation
