-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Dilation and isolated coefficients of finite Fourier products -/

@[expose] public noncomputable section

namespace Holland.Counterexample

abbrev Spectrum := AddMonoidAlgebra ℝ ℤ

/-- Substitution of the multiple L of the circle argument. -/
def dilate (L : ℤ) : Spectrum →+* Spectrum :=
  AddMonoidAlgebra.mapDomainRingHom ℝ (AddMonoidHom.mulLeft L)

@[simp] theorem dilate_single (L n : ℤ) (a : ℝ) :
    dilate L (AddMonoidAlgebra.single n a) = AddMonoidAlgebra.single (L*n) a := by
  change AddMonoidAlgebra.mapDomain (AddMonoidHom.mulLeft L) _ = _
  exact AddMonoidAlgebra.mapDomain_single

/-- A support radius measured on both sides of zero. -/
def Within (p : Spectrum) (D : ℤ) : Prop := ∀ k ∈ p.coeff.support, |k| ≤ D

theorem coeff_mul_dilate (p q : Spectrum) (L k : ℤ) :
    (p * dilate L q).coeff k =
      ∑ n ∈ q.coeff.support, p.coeff (k-L*n) * q.coeff n := by
  classical
  have expanded : q = ∑ n ∈ q.coeff.support, AddMonoidAlgebra.single n (q.coeff n) :=
    (AddMonoidAlgebra.sum_coeff_single q).symm
  conv_lhs => rw [expanded]
  simp only [map_sum, Finset.mul_sum, dilate_single, AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply, AddMonoidAlgebra.coeff_mul_single_apply, sub_eq_add_neg]

theorem within_coeff_eq_zero {p : Spectrum} {D k : ℤ} (hp : Within p D) (hk : D < |k|) :
    p.coeff k = 0 := by
  by_contra h
  exact hk.not_ge (hp k (Finsupp.mem_support_iff.mpr h))

private theorem large_multiple {L n : ℤ} (hL : 0 < L) (hn : n ≠ 0) :
    L ≤ |L*n| := by
  rw [abs_mul, abs_of_pos hL]
  have ha : 0 < |n| := abs_pos.mpr hn
  simpa using (mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ |n| by omega) hL.le)

/-- There is at most one translated support interval containing a fixed frequency. -/
theorem translates_disjoint {D L n m h k : ℤ} (hL : 0 < L) (hgap : 2*D < L)
    (hh : |h| ≤ D) (hk : |k| ≤ D) (eqn : L*n+h = L*m+k) : n = m ∧ h = k := by
  have hn : n = m := by
    by_contra hn
    have low := large_multiple hL (sub_ne_zero.mpr hn)
    have diff : L*(n-m) = k-h := by linear_combination eqn
    rw [diff] at low
    have high := abs_sub k h
    omega
  subst m
  exact ⟨rfl, by omega⟩

theorem coeff_at_translate {p : Spectrum} (q : Spectrum) {D L : ℤ} (hp : Within p D)
    (hL : 0 < L) (hgap : 2*D < L) (n h : ℤ) (hh : |h| ≤ D) :
    (p * dilate L q).coeff (L*n+h) = p.coeff h * q.coeff n := by
  classical
  rw [coeff_mul_dilate]
  rw [Finset.sum_eq_single n]
  · simp
  · intro b _ hbn
    apply mul_eq_zero_of_left
    apply within_coeff_eq_zero hp
    by_contra! hsmall
    exact hbn (translates_disjoint hL hgap hsmall hh
      (show L*b + (L*n+h-L*b) = L*n+h by ring)).1
  · intro hn
    simp [Finsupp.notMem_support_iff.mp hn]

theorem constant_mul_dilate {p : Spectrum} (q : Spectrum) {D L : ℤ}
    (hp : Within p D) (hD : 0 ≤ D) (hL : D < L) :
    (p * dilate L q).coeff 0 = p.coeff 0 * q.coeff 0 := by
  classical
  rw [coeff_mul_dilate, Finset.sum_eq_single (0:ℤ)]
  · simp
  · intro b _ hb
    apply mul_eq_zero_of_left
    apply within_coeff_eq_zero hp
    simpa using hL.trans_le (large_multiple (hD.trans_lt hL) hb)
  · intro h
    simp [Finsupp.notMem_support_iff.mp h]

end Holland.Counterexample
