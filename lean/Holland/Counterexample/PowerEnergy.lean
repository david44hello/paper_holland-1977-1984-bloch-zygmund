-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Holland.Counterexample.Energy
import Mathlib.Analysis.PSeries
import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.Tactic

/-! # Real powers of the coefficients of separated finite products -/

@[expose] public noncomputable section

namespace Holland.Counterexample.Energy

open MeasureTheory
open scoped Pointwise

/-- Sum over all signed frequencies of the absolute coefficient to a real power. -/
def rpowMass (p : Spectrum) (s : ℝ) : ℝ := ∑ k ∈ p.coeff.support, |p.coeff k| ^ s

theorem rpowMass_mul_dilate {p : Spectrum} (q : Spectrum) {D L : ℤ} (hw : Within p D)
    (hL : 0 < L) (hgap : 2 * D < L) (s : ℝ) :
    rpowMass (p * dilate L q) s = rpowMass p s * rpowMass q s := by
  classical
  symm
  unfold rpowMass
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  apply Finset.sum_nbij (fun z : ℤ × ℤ ↦ L * z.2 + z.1)
  · rintro ⟨a,i⟩ hai
    obtain ⟨ha, hi⟩ := Finset.mem_product.mp hai
    apply Finsupp.mem_support_iff.mpr
    rw [coeff_at_translate q hw hL hgap i a (hw a ha)]
    exact mul_ne_zero (Finsupp.mem_support_iff.mp ha) (Finsupp.mem_support_iff.mp hi)
  · rintro ⟨a,i⟩ hai ⟨b,j⟩ hbj h
    obtain ⟨hij, hab⟩ := translates_disjoint hL hgap
      (hw a (Finset.mem_product.mp hai).1) (hw b (Finset.mem_product.mp hbj).1) h
    exact Prod.ext hab hij
  · intro k hk
    have hn := Finsupp.mem_support_iff.mp hk
    rw [coeff_mul_dilate] at hn
    obtain ⟨i, hi, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
    refine ⟨(k - L * i, i), Finset.mem_product.mpr
      ⟨Finsupp.mem_support_iff.mpr (left_ne_zero_of_mul hterm), hi⟩, ?_⟩
    dsimp
    ring
  · rintro ⟨a,i⟩ hai
    change |p.coeff a| ^ s * |q.coeff i| ^ s = |(p * dilate L q).coeff (L * i + a)| ^ s
    rw [coeff_at_translate q hw hL hgap i a (hw a (Finset.mem_product.mp hai).1),
      abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]

theorem rpowMass_stageProduct {q : ℕ → Spectrum} {L d : ℕ → ℤ}
    (H : StageMoments.Separation q L d) (s : ℝ) (t : ℕ) :
    rpowMass (StageMoments.stageProduct q L t) s = ∏ i ∈ Finset.range t, rpowMass (q i) s := by
  induction t with
  | zero =>
    have h1 : (1 : Spectrum).coeff.support = {0} := AddMonoidAlgebra.support_coeff_one
    simp only [StageMoments.stageProduct, Finset.range_zero, Finset.prod_empty, rpowMass, h1,
      Finset.sum_singleton, AddMonoidAlgebra.coeff_one_zero, abs_one, Real.one_rpow]
  | succ t ih =>
    have hw : Within (StageMoments.stageProduct q L t) (∑ i ∈ Finset.range t, d i) :=
      StageMoments.within_prod _ (fun i _ ↦ H.within i)
    have hd := Finset.sum_nonneg (s := Finset.range t) (fun i _ ↦ H.radius_nonneg i)
    have hg := H.gap t
    rw [Finset.prod_range_succ (fun i ↦ rpowMass (q i) s)]
    change rpowMass (∏ i ∈ Finset.range (t + 1), dilate (L i) (q i)) s = _
    rw [Finset.prod_range_succ]
    change rpowMass (StageMoments.stageProduct q L t * dilate (L t) (q t)) s = _
    rw [rpowMass_mul_dilate (q t) (L := L t) hw (by omega) (by omega), ih]

/-- A uniform signed stage bound passes to the positive coefficients
whenever the stabilization intervals exhaust the positive frequencies. -/
theorem summable_positiveCoeff_rpow_of_stage_bound (μ : Measure Torus) (p : ℕ → Spectrum)
    (D : ℕ → ℤ) (hcover : ∀ N : ℕ, ∃ t, (N : ℤ) ≤ D t)
    (hs : ∀ t k, |k| ≤ D t → fsCoeff μ k = ((p t).coeff k : ℂ))
    {s B : ℝ} (hspos : 0 < s) (hB : ∀ t, rpowMass (p t) s ≤ B) :
    Summable (fun j ↦ Paper.positiveCoeff μ j ^ s) := by
  apply summable_of_sum_range_le (c := B) (fun j ↦ Real.rpow_nonneg (norm_nonneg _) _)
  intro N
  obtain ⟨t, ht⟩ := hcover N
  let emb : ℕ ↪ ℤ := ⟨fun j ↦ (j : ℤ) + 1, fun i j h ↦ by dsimp at h; omega⟩
  let f (k : ℤ) : ℝ := |(p t).coeff k| ^ s
  have hf : HasSum f (rpowMass (p t) s) := by
    apply hasSum_sum_of_ne_finset_zero
    intro k hk
    simp [f, Finsupp.notMem_support_iff.mp hk, Real.zero_rpow hspos.ne']
  calc
    _ = ∑ j ∈ Finset.range N, f (emb j) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' := Finset.mem_range.mp hj
      have hin : |(j : ℤ) + 1| ≤ D t := by
        rw [abs_of_nonneg (show 0 ≤ (j : ℤ) + 1 by positivity)]
        omega
      change ‖fsCoeff μ ((j + 1 : ℕ) : ℤ)‖ ^ s = |(p t).coeff ((j : ℤ) + 1)| ^ s
      rw [Nat.cast_add, Nat.cast_one, hs t _ hin, Complex.norm_real, Real.norm_eq_abs]
    _ = ∑ k ∈ (Finset.range N).map emb, f k := by simp
    _ ≤ ∑' k, f k := hf.summable.sum_le_tsum _ (fun k _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    _ ≤ B := hf.tsum_eq.le.trans (hB t)

private theorem amplitude_nonneg (R i : ℕ) : 0 ≤ amplitude R i := by
  unfold amplitude
  positivity

/-- A nonzero frequency in the square comes from a single ordered pair.
The order of the pair records the sign of the lag. -/
private theorem nonzero_lag_pair (R : ℕ) (k : ℤ) (hk : k ≠ 0)
    (hc : (lacunarySquare R).coeff k ≠ 0) :
    ∃ z ∈ Finset.range R ×ˢ Finset.range R,
      (frequency z.2 : ℤ) - frequency z.1 = k ∧
      (lacunarySquare R).coeff k = amplitude R z.1 * amplitude R z.2 := by
  rw [coeff_lacunarySquare] at hc
  obtain ⟨j, hj, hrow⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
  obtain ⟨i, hi, hpair⟩ := Finset.exists_ne_zero_of_sum_ne_zero hrow
  have hlag : (frequency j : ℤ) - frequency i = k := by
    by_contra h
    simp [h] at hpair
  refine ⟨(i,j), Finset.mem_product.mpr ⟨hi, hj⟩, hlag, ?_⟩
  rcases lt_trichotomy i j with hij | hij | hji
  · rw [← hlag]
    exact (coeff_lacunarySquare_lag hij (Finset.mem_range.mp hj)).trans (mul_comm _ _)
  · subst j
    exact False.elim (hk (by simpa using hlag.symm))
  · have hneg : -k = (frequency i : ℤ) - frequency j := by omega
    rw [← coeffEven_lacunarySquare R k, hneg, coeff_lacunarySquare_lag hji (Finset.mem_range.mp hi)]

theorem rpowMass_lacunarySquare_le_amplitude {R : ℕ} (hR : 0 < R) (s : ℝ) :
    rpowMass (lacunarySquare R) s ≤ 1 + (∑ i ∈ Finset.range R, amplitude R i ^ s) ^ 2 := by
  classical
  let p := lacunarySquare R
  let T := p.coeff.support.erase 0
  have rep (k : ℤ) (hk : k ∈ T) := nonzero_lag_pair R k (Finset.mem_erase.mp hk).1
    (Finsupp.mem_support_iff.mp (Finset.mem_erase.mp hk).2)
  choose! u hu hlag hweight using rep
  have hinj : Set.InjOn u (T : Set ℤ) := by
    intro a ha b hb hab
    rw [← hlag a ha, ← hlag b hb, hab]
  have hsum : (∑ k ∈ T, |p.coeff k| ^ s) ≤
      ∑ z ∈ Finset.range R ×ˢ Finset.range R, amplitude R z.1 ^ s * amplitude R z.2 ^ s := by
    apply Finset.sum_le_sum_of_injOn u hinj (Finset.image_subset_iff.mpr hu)
    · intro k hk
      change |(lacunarySquare R).coeff k| ^ s ≤ _
      rw [hweight k hk, abs_of_nonneg (mul_nonneg (amplitude_nonneg _ _) (amplitude_nonneg _ _)),
        Real.mul_rpow (amplitude_nonneg _ _) (amplitude_nonneg _ _)]
    · exact fun z _ _ ↦ mul_nonneg (Real.rpow_nonneg (amplitude_nonneg _ _) _)
        (Real.rpow_nonneg (amplitude_nonneg _ _) _)
  have hp : p.coeff 0 = 1 := coeff_zero_lacunarySquare hR
  have h0 : 0 ∈ p.coeff.support := Finsupp.mem_support_iff.mpr (hp.trans_ne one_ne_zero)
  change (∑ k ∈ p.coeff.support, |p.coeff k| ^ s) ≤ _
  rw [← Finset.add_sum_erase _ (fun k ↦ |p.coeff k| ^ s) h0, hp, abs_one, Real.one_rpow]
  apply add_le_add le_rfl
  rw [sq, Finset.sum_mul_sum, ← Finset.sum_product']
  exact hsum

/-- The real p-series beginning at one. -/
def pSeriesSum (a : ℝ) := ∑' i : ℕ, ((i : ℝ) + 1) ^ (-a)

private theorem summable_pSeries {a : ℝ} (ha : 1 < a) :
    Summable (fun i : ℕ ↦ ((i : ℝ) + 1) ^ (-a)) := by
  have h := Real.summable_nat_rpow.mpr (by linarith : -a < -1)
  simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr h

private theorem amplitude_rpow {R : ℕ} (hR : 0 < R) (i : ℕ) (s : ℝ) :
    amplitude R i ^ s = harmonicMass R ^ (-(s / 2)) * ((i : ℝ) + 1) ^ (-(s / 2)) := by
  have hx {x : ℝ} (h : 0 ≤ x) : (Real.sqrt x)⁻¹ ^ s = x ^ (-(s / 2)) := by
    rw [← Real.rpow_neg_eq_inv_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul h]
    congr 1
    ring
  rw [amplitude, Real.mul_rpow (inv_nonneg.mpr (Real.sqrt_nonneg (harmonicMass R)))
    (inv_nonneg.mpr (Real.sqrt_nonneg ((i : ℝ) + 1))), hx (harmonicMass_pos hR).le,
    hx (x := (i : ℝ) + 1) (by positivity)]

theorem rpowMass_lacunarySquare_le {R : ℕ} (hR : 0 < R) {s : ℝ} (hs : 2 < s) :
    rpowMass (lacunarySquare R) s ≤ 1 + pSeriesSum (s / 2) ^ 2 * harmonicMass R ^ (-s) := by
  have hsum : (∑ i ∈ Finset.range R, amplitude R i ^ s) ≤
      harmonicMass R ^ (-(s / 2)) * pSeriesSum (s / 2) := by
    simp_rw [amplitude_rpow hR]
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left
      ((summable_pSeries (by linarith : 1 < s / 2)).sum_le_tsum _ (fun i _ ↦ by positivity))
      (Real.rpow_nonneg (harmonicMass_pos hR).le _)
  have hw : (harmonicMass R ^ (-(s / 2))) ^ 2 = harmonicMass R ^ (-s) := by
    rw [sq, ← Real.rpow_add (harmonicMass_pos hR)]
    congr 1
    ring
  refine (rpowMass_lacunarySquare_le_amplitude hR s).trans ?_
  calc
    _ ≤ 1 + (harmonicMass R ^ (-(s / 2)) * pSeriesSum (s / 2)) ^ 2 :=
      add_le_add le_rfl (pow_le_pow_left₀
        (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (amplitude_nonneg _ _) _) hsum 2)
    _ = _ := by rw [mul_pow, hw, mul_comm (harmonicMass R ^ (-s))]

theorem rpowMass_lacunaryProduct_le {R : ℕ → ℕ} {L d : ℕ → ℤ}
    (H : StageMoments.Separation (fun i ↦ lacunarySquare (R i)) L d)
    (hR : ∀ i, 0 < R i) (hH : ∀ i : ℕ, (i : ℝ) + 1 ≤ harmonicMass (R i))
    {s : ℝ} (hs : 2 < s) (t : ℕ) :
    rpowMass (StageMoments.stageProduct (fun i ↦ lacunarySquare (R i)) L t) s ≤
      Real.exp (pSeriesSum (s / 2) ^ 2 * pSeriesSum s) := by
  let c := pSeriesSum (s / 2) ^ 2
  let w (i : ℕ) := c * ((i : ℝ) + 1) ^ (-s)
  have hc : 0 ≤ c := sq_nonneg _
  have hw (i : ℕ) : 0 ≤ w i :=
    mul_nonneg hc (Real.rpow_nonneg (show 0 ≤ (i : ℝ) + 1 by positivity) _)
  have hn (i : ℕ) : 0 ≤ rpowMass (lacunarySquare (R i)) s :=
    Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  rw [rpowMass_stageProduct H]
  calc
    _ ≤ ∏ i ∈ Finset.range t, (1 + w i) := by
      apply Finset.prod_le_prod₀ (fun i _ ↦ hn i)
      intro i _
      refine (rpowMass_lacunarySquare_le (hR i) hs).trans ?_
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (by positivity) (hH i) (by linarith)) hc)
    _ ≤ Real.exp (∑ i ∈ Finset.range t, w i) := Real.prod_one_add_le_exp_sum _ hw
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      simp only [w, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        ((summable_pSeries (by linarith : 1 < s)).sum_le_tsum _ (fun i _ ↦ by positivity)) hc

end Holland.Counterexample.Energy
