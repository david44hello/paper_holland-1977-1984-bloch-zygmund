-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Holland.Counterexample.Dilation
public import Holland.Counterexample.Laurent
public import Holland.Counterexample.Singularity
public import Holland.Counterexample.WeakLimit
import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.Tactic

/-! # Separated moments of dilated finite spectra

The radius of a powered product is bounded by the sum of its individual
radii with multiplicity. Removing its greatest index therefore isolates
the constant term at every step. Multiplication by the finite-stage
density raises every test exponent by one at the indices in the test.
-/

@[expose] public noncomputable section

namespace Holland.Counterexample.StageMoments

open MeasureTheory Filter
open scoped Pointwise Topology

theorem within_one : Within (1 : Spectrum) 0 := by
  intro k hk
  have h : k ∈ ({0} : Finset ℤ) := AddMonoidAlgebra.support_coeff_one_subset hk
  rw [Finset.mem_singleton.mp h, abs_zero]

theorem within_mul {p q : Spectrum} {a b : ℤ} (hp : Within p a) (hq : Within q b) :
    Within (p * q) (a + b) := by
  intro k hk
  obtain ⟨i, hi, j, hj, rfl⟩ := Finset.mem_add.mp (AddMonoidAlgebra.support_coeff_mul_subset p q hk)
  exact (abs_add_le i j).trans (add_le_add (hp i hi) (hq j hj))

theorem within_pow {p : Spectrum} {a : ℤ} (hp : Within p a) (n : ℕ) :
    Within (p ^ n) ((n : ℤ) * a) := by
  induction n with
  | zero => simpa using within_one
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact within_mul ih hp

theorem within_prod {ι : Type*} {p : ι → Spectrum} {a : ι → ℤ} (s : Finset ι)
    (hp : ∀ i ∈ s, Within (p i) (a i)) : Within (∏ i ∈ s, p i) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using within_one
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact within_mul (hp i (Finset.mem_insert_self _ _))
      (ih fun j hj ↦ hp j (Finset.mem_insert_of_mem hj))

theorem within_dilate {p : Spectrum} {a : ℤ} (hp : Within p a) (L : ℤ) :
    Within (dilate L p) (|L| * a) := by
  intro k hk
  change k ∈ (Finsupp.mapDomain (fun j : ℤ ↦ L * j) p.coeff).support at hk
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hk)
  exact (abs_mul L j).le.trans (mul_le_mul_of_nonneg_left (hp j hj) (abs_nonneg L))

/-- `d i` bounds the frequencies after dilation at index `i`. -/
structure Separation (q : ℕ → Spectrum) (L d : ℕ → ℤ) : Prop where
  radius_nonneg : ∀ i, 0 ≤ d i
  within : ∀ i, Within (dilate (L i) (q i)) (d i)
  gap : ∀ i, 3 * (∑ j ∈ Finset.range i, d j) < L i

variable {q : ℕ → Spectrum} {L d : ℕ → ℤ}

theorem Separation.of_undilated (r : ℕ → ℕ) (hq : ∀ i, Within (q i) (r i))
    (hL : ∀ i, 3 * (∑ j ∈ Finset.range i, |L j| * (r j : ℤ)) < L i) :
    Separation q L (fun i ↦ |L i| * (r i : ℤ)) :=
  ⟨fun i ↦ mul_nonneg (abs_nonneg (L i)) (Int.natCast_nonneg (r i)), fun i ↦ within_dilate (hq i) _, hL⟩

theorem within_prod_dilate_pow (H : Separation q L d) (s : Finset ℕ) (e : ℕ → ℕ)
    (he : ∀ i ∈ s, e i ≤ 3) :
    Within (∏ i ∈ s, dilate (L i) (q i) ^ e i) (3 * ∑ i ∈ s, d i) := by
  have h := within_prod s (fun i _ ↦ within_pow (H.within i) (e i))
  intro k hk
  refine (h k hk).trans ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi ↦
    mul_le_mul_of_nonneg_right (by exact_mod_cast he i hi) (H.radius_nonneg i)

/-- The constant term factors for every finite set of stages, including
sparse tests and exponents zero. -/
theorem coeff_prod_dilate_pow (H : Separation q L d) (s : Finset ℕ) (e : ℕ → ℕ)
    (he : ∀ i ∈ s, e i ≤ 3) :
    (∏ i ∈ s, dilate (L i) (q i) ^ e i).coeff 0 = ∏ i ∈ s, ((q i) ^ e i).coeff 0 := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert i s hlt ih =>
    have hi : i ∉ s := fun h ↦ (hlt i h).false
    have hs : s ⊆ Finset.range i := fun j hj ↦ Finset.mem_range.mpr (hlt j hj)
    have hes : ∀ j ∈ s, e j ≤ 3 := fun j hj ↦ he j (Finset.mem_insert_of_mem hj)
    have hsum : (∑ j ∈ s, d j) ≤ ∑ j ∈ Finset.range i, d j :=
      Finset.sum_le_sum_of_subset_of_nonneg hs (fun j _ _ ↦ H.radius_nonneg j)
    have hgap : 3 * (∑ j ∈ s, d j) < L i :=
      (mul_le_mul_of_nonneg_left hsum (by decide : (0 : ℤ) ≤ 3)).trans_lt (H.gap i)
    have hpos : 0 ≤ 3 * (∑ j ∈ s, d j) :=
      mul_nonneg (by decide) (Finset.sum_nonneg fun j _ ↦ H.radius_nonneg j)
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    rw [mul_comm (dilate (L i) (q i) ^ e i), ← map_pow (dilate (L i)) (q i) (e i)]
    rw [constant_mul_dilate _ (within_prod_dilate_pow H s e hes) hpos hgap, ih hes, mul_comm]

/-- Density polynomial of the first `n` stages. -/
def stageProduct (q : ℕ → Spectrum) (L : ℕ → ℤ) (n : ℕ) : Spectrum :=
  ∏ i ∈ Finset.range n, dilate (L i) (q i)

/-- The finite density shifts the exponents of the tested factors. At
every untested index its constant-term contribution is one. -/
theorem coeff_test_mul_stageProduct (H : Separation q L d) (h₁ : ∀ i, (q i).coeff 0 = 1)
    (s : Finset ℕ) (e : ℕ → ℕ) (he : ∀ i ∈ s, e i ≤ 2) {n : ℕ} (hs : s ⊆ Finset.range n) :
    ((∏ i ∈ s, dilate (L i) (q i) ^ e i) * stageProduct q L n).coeff 0 =
      ∏ i ∈ s, ((q i) ^ (e i + 1)).coeff 0 := by
  let f (i : ℕ) := if i ∈ s then e i else 0
  have hpad : (∏ i ∈ s, dilate (L i) (q i) ^ e i) =
      ∏ i ∈ Finset.range n, dilate (L i) (q i) ^ f i := by
    apply Finset.prod_subset_one_on_sdiff hs
    · intro i hi
      simp [f, (Finset.mem_sdiff.mp hi).2]
    · intro i hi
      simp [f, hi]
  have hdeg (i : ℕ) (_ : i ∈ Finset.range n) : f i + 1 ≤ 3 := by
    by_cases hi : i ∈ s
    · simpa [f, hi] using Nat.succ_le_succ (he i hi)
    · simp [f, hi]
  rw [hpad, stageProduct, ← Finset.prod_mul_distrib]
  simp_rw [← pow_succ]
  rw [coeff_prod_dilate_pow H _ (fun i ↦ f i + 1) hdeg]
  symm
  apply Finset.prod_subset_one_on_sdiff hs
  · intro i hi
    simp [f, (Finset.mem_sdiff.mp hi).2, h₁]
  · intro i hi
    simp [f, hi]

theorem eval_dilate (p : Spectrum) (L : ℤ) (t : Torus) :
    Laurent.eval (dilate L p) t = Laurent.eval p (L • t) := by
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add p r hp hr => simp only [map_add, Laurent.eval_add, hp, hr]
  | single n a =>
    simp only [dilate_single, Laurent.eval_single, fourier_apply, smul_smul, mul_comm n L]

theorem invert_dilate (L : ℤ) (r : Spectrum) : LaurentPolynomial.invert (dilate L r) =
    dilate L (LaurentPolynomial.invert r) := by
  induction r using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single n a =>
    have hs (j : ℤ) : LaurentPolynomial.invert (AddMonoidAlgebra.single j a : Spectrum) =
        AddMonoidAlgebra.single (-j) a :=
      AddMonoidAlgebra.domCongr_single (R := ℝ) (AddEquiv.neg ℤ) j a
    simp only [dilate_single, hs, mul_neg]

theorem coeffEven_dilate {p : Spectrum} (hp : Laurent.CoeffEven p) (L : ℤ) :
    Laurent.CoeffEven (dilate L p) := by
  rw [Laurent.coeffEven_iff_invert_eq, invert_dilate, (Laurent.coeffEven_iff_invert_eq p).mp hp]

/-- The shape and normalization of the individual density factors. -/
structure DensityFactors (q : ℕ → Spectrum) : Prop where
  even : ∀ i, Laurent.CoeffEven (q i)
  nonneg : ∀ i t, 0 ≤ (Laurent.eval (q i) t).re
  normalized : ∀ i, (q i).coeff 0 = 1

def observable (q : ℕ → Spectrum) (L : ℕ → ℤ) (i : ℕ) (t : Torus) : ℝ :=
  (Laurent.eval (dilate (L i) (q i)) t).re

theorem continuous_observable (q : ℕ → Spectrum) (L : ℕ → ℤ) (i : ℕ) :
    Continuous (observable q L i) :=
  Complex.continuous_re.comp (Laurent.continuous_eval _)

private theorem coe_prod_observable (F : DensityFactors q) (L : ℕ → ℤ)
    (s : Finset ℕ) (e : ℕ → ℕ) (t : Torus) :
    ((∏ i ∈ s, observable q L i t ^ e i : ℝ) : ℂ) =
      Laurent.eval (∏ i ∈ s, dilate (L i) (q i) ^ e i) t := by
  change Complex.ofRealHom (∏ i ∈ s, observable q L i t ^ e i) =
    Laurent.evalHom t (∏ i ∈ s, dilate (L i) (q i) ^ e i)
  simp only [map_prod, map_pow]
  exact Finset.prod_congr rfl fun i _ ↦ congrArg (fun z : ℂ ↦ z ^ e i)
    ((coeffEven_dilate (F.even i) (L i)).ofReal_re_eval t)

theorem integral_haar_prod (H : Separation q L d) (F : DensityFactors q)
    (s : Finset ℕ) (e : ℕ → ℕ) (he : ∀ i ∈ s, e i ≤ 3) :
    (∫ t, ∏ i ∈ s, observable q L i t ^ e i ∂haar) = ∏ i ∈ s, ((q i) ^ e i).coeff 0 := by
  apply Complex.ofReal_inj.mp
  rw [← integral_complex_ofReal]
  simp_rw [coe_prod_observable F L s e]
  rw [Laurent.integral_eval, coeff_prod_dilate_pow H s e he]

theorem even_stageProduct (F : DensityFactors q) (L : ℕ → ℤ) (n : ℕ) :
    Laurent.CoeffEven (stageProduct q L n) := by
  induction n with
  | zero => simp [stageProduct, Laurent.coeffEven_iff_invert_eq]
  | succ n ih =>
    rw [stageProduct, Finset.prod_range_succ]
    exact ih.mul (coeffEven_dilate (F.even n) (L n))

theorem nonneg_stageProduct (F : DensityFactors q) (L : ℕ → ℤ) (n : ℕ) (t : Torus) :
    0 ≤ (Laurent.eval (stageProduct q L n) t).re := by
  have h := congrArg Complex.re (coe_prod_observable F L (Finset.range n) (fun _ ↦ 1) t)
  simp only [pow_one, Complex.ofReal_re] at h
  rw [stageProduct, ← h]
  apply Finset.prod_nonneg
  intro i _
  simpa only [observable, eval_dilate] using F.nonneg i (L i • t)

theorem coeff_zero_stageProduct (H : Separation q L d) (h₁ : ∀ i, (q i).coeff 0 = 1) (n : ℕ) :
    (stageProduct q L n).coeff 0 = 1 := by
  simpa [stageProduct, h₁] using
    coeff_prod_dilate_pow H (Finset.range n) (fun _ ↦ 1) (fun _ _ ↦ by decide)

/-- The probability measure whose density is the product through index `n - 1`. -/
def probability (H : Separation q L d) (F : DensityFactors q) (n : ℕ) : ProbabilityMeasure Torus :=
  ⟨Laurent.densityMeasure (stageProduct q L n),
    Laurent.isProbabilityMeasure_densityMeasure (nonneg_stageProduct F L n)
      (coeff_zero_stageProduct H F.normalized n)⟩

theorem integral_probability_prod (H : Separation q L d) (F : DensityFactors q)
    (s : Finset ℕ) (e : ℕ → ℕ) (he : ∀ i ∈ s, e i ≤ 2) {n : ℕ} (hs : s ⊆ Finset.range n) :
    (∫ t, ∏ i ∈ s, observable q L i t ^ e i ∂(probability H F n : Measure Torus)) =
      ∏ i ∈ s, ((q i) ^ (e i + 1)).coeff 0 := by
  apply Complex.ofReal_inj.mp
  rw [← integral_complex_ofReal]
  simp_rw [coe_prod_observable F L s e]
  change (∫ t, Laurent.eval _ t ∂Laurent.densityMeasure (stageProduct q L n)) = _
  rw [Laurent.integral_eval_densityMeasure (even_stageProduct F L n) (nonneg_stageProduct F L n),
    coeff_test_mul_stageProduct H F.normalized s e he hs]

/-- Every finite continuous moment test stabilizes as soon as all its
indices occur in the density. The same weak limit works for all tests. -/
theorem integral_weakLimit_prod (H : Separation q L d) (F : DensityFactors q)
    (s : Finset ℕ) (e : ℕ → ℕ) (he : ∀ i ∈ s, e i ≤ 2) :
    (∫ t, ∏ i ∈ s, observable q L i t ^ e i ∂(weakLimit (probability H F) : Measure Torus)) =
      ∏ i ∈ s, ((q i) ^ (e i + 1)).coeff 0 := by
  let f : C(Torus, ℝ) := ⟨fun t ↦ ∏ i ∈ s, observable q L i t ^ e i,
    continuous_finsetProd s fun i _ ↦ (continuous_observable q L i).pow (e i)⟩
  apply integral_weakLimit (probability H F) f
  obtain ⟨N, hN⟩ := s.exists_nat_subset_range
  filter_upwards [eventually_ge_atTop N] with n hn
  exact integral_probability_prod H F s e he (hN.trans (Finset.range_mono hn))

/-- Singularity of the weak limit from the numerical second and third
moments of the undilated spectra. -/
theorem mutuallySingular_weakLimit (H : Separation q L d) (F : DensityFactors q)
    (h₂ : ∀ i, (7 / 4 : ℝ) ≤ ((q i) ^ 2).coeff 0 ∧ ((q i) ^ 2).coeff 0 ≤ 2)
    (h₃ : ∀ i, ((q i) ^ 3).coeff 0 ≤ 6) :
    (weakLimit (probability H F) : Measure Torus).MutuallySingular haar := by
  have hm (i a : ℕ) (ha : a ≤ 3) :
      (∫ t, observable q L i t ^ a ∂haar) = ((q i) ^ a).coeff 0 := by
    simpa using integral_haar_prod H F {i} (fun _ ↦ a) (fun _ _ ↦ ha)
  have hμ (i a : ℕ) (ha : a ≤ 2) :
      (∫ t, observable q L i t ^ a ∂(weakLimit (probability H F) : Measure Torus)) =
        ((q i) ^ (a + 1)).coeff 0 := by
    simpa using integral_weakLimit_prod H F {i} (fun _ ↦ a) (fun _ _ ↦ ha)
  apply mutuallySingular_haar_of_productMoments _ (observable q L) (continuous_observable q L)
  · intro i
    simpa [F.normalized] using hm i 1 (by decide)
  · intro i
    rw [hm i 2 (by decide)]
    exact h₂ i
  · intro i
    rw [hm i 3 (by decide)]
    exact h₃ i
  · intro i j hij
    simpa [hij, F.normalized] using
      integral_haar_prod H F {i, j} (fun _ ↦ 1) (fun _ _ ↦ by decide)
  · intro i
    rw [hm i 2 (by decide)]
    simpa only [pow_one] using hμ i 1 (by decide)
  · intro i
    rw [hm i 3 (by decide)]
    exact hμ i 2 (by decide)
  · intro i j hij
    rw [hm i 2 (by decide), hm j 2 (by decide)]
    simpa [hij] using
      integral_weakLimit_prod H F {i, j} (fun _ ↦ 1) (fun _ _ ↦ by decide)

/-- Largest possible absolute lag among the first `R` frequencies. -/
def lacunaryRadius (R : ℕ) : ℕ := frequency (R - 1) - frequency 0

theorem within_lacunarySquare (R : ℕ) : Within (lacunarySquare R) (lacunaryRadius R) := by
  have bounds (i : ℕ) (hi : i ∈ Finset.range R) :
      frequency 0 ≤ frequency i ∧ frequency i ≤ frequency (R - 1) := by
    have hi' := Finset.mem_range.mp hi
    exact ⟨frequency_strictMono.monotone (Nat.zero_le _), frequency_strictMono.monotone (by omega)⟩
  intro k hk
  by_contra hfar
  apply (Finsupp.mem_support_iff.mp hk)
  rw [coeff_lacunarySquare]
  refine Finset.sum_eq_zero fun j hj ↦ Finset.sum_eq_zero fun i hi ↦ ?_
  refine if_neg (fun he ↦ hfar ?_)
  rw [← he, lacunaryRadius, Nat.cast_sub (frequency_strictMono.monotone (Nat.zero_le _)), abs_le]
  obtain ⟨hi₁, hi₂⟩ := bounds i hi
  obtain ⟨hj₁, hj₂⟩ := bounds j hj
  constructor <;> omega

theorem separation_lacunarySquare (R : ℕ → ℕ) (L : ℕ → ℤ)
    (hL : ∀ i, 3 * (∑ j ∈ Finset.range i, |L j| * (lacunaryRadius (R j) : ℤ)) < L i) :
    Separation (fun i ↦ lacunarySquare (R i)) L (fun i ↦ |L i| * (lacunaryRadius (R i) : ℤ)) :=
  Separation.of_undilated _ (fun i ↦ within_lacunarySquare (R i)) hL

theorem densityFactors_lacunarySquare (R : ℕ → ℕ) (hR : ∀ i, 0 < R i) :
    DensityFactors (fun i ↦ lacunarySquare (R i)) :=
  ⟨fun i ↦ coeffEven_lacunarySquare (R i), fun i ↦ re_eval_lacunarySquare_nonneg (R i),
    fun i ↦ coeff_zero_lacunarySquare (hR i)⟩

end Holland.Counterexample.StageMoments
