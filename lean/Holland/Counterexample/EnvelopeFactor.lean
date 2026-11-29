-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Holland.Counterexample.Moments
public import Holland.Counterexample.DyadicProduct
import Mathlib.Tactic

/-! # Weighted lacunary square for a monotone block envelope

Index `j` represents the paper's index `j + 1`. In particular the
inclusive weight sum in its denominator is `prefixSum u (j + 1)`.
-/

@[expose] public noncomputable section

namespace Holland.Counterexample.EnvelopeFactor

open MeasureTheory Filter

def sample (b : ℕ → ℝ) (ell j : ℕ) := b (ell + 4 * (j + 1))

def prefixSum (u : ℕ → ℝ) (n : ℕ) := ∑ j ∈ Finset.range n, u j
def mass (u : ℕ → ℝ) (R : ℕ) := ∑ j ∈ Finset.range R, u j ^ 2 / prefixSum u (j + 1)
def weight (u : ℕ → ℝ) (R j : ℕ) := u j / Real.sqrt (prefixSum u (j + 1) * mass u R)

variable {u : ℕ → ℝ} {R : ℕ}

theorem prefixSum_succ (u : ℕ → ℝ) (j : ℕ) : prefixSum u (j + 1) = prefixSum u j + u j :=
  Finset.sum_range_succ _ _

theorem prefixSum_nonneg (hu : ∀ j, 0 < u j) (j : ℕ) : 0 ≤ prefixSum u j :=
  Finset.sum_nonneg fun i _ ↦ (hu i).le

theorem prefixSum_succ_pos (hu : ∀ j, 0 < u j) (j : ℕ) : 0 < prefixSum u (j + 1) := by
  rw [prefixSum_succ]
  exact add_pos_of_nonneg_of_pos (prefixSum_nonneg hu j) (hu j)

theorem mass_pos (hu : ∀ j, 0 < u j) (hR : 0 < R) : 0 < mass u R :=
  Finset.sum_pos (fun j _ ↦ div_pos (pow_pos (hu j) 2) (prefixSum_succ_pos hu j))
    ⟨0, Finset.mem_range.mpr hR⟩

theorem weight_pos (hu : ∀ j, 0 < u j) (hR : 0 < R) (j : ℕ) : 0 < weight u R j :=
  div_pos (hu j) (Real.sqrt_pos.mpr (mul_pos (prefixSum_succ_pos hu j) (mass_pos hu hR)))

theorem weight_sq (hu : ∀ j, 0 < u j) (hR : 0 < R) (j : ℕ) :
    weight u R j ^ 2 = (u j ^ 2 / prefixSum u (j + 1)) / mass u R := by
  rw [weight, div_pow, Real.sq_sqrt (mul_pos (prefixSum_succ_pos hu j) (mass_pos hu hR)).le, div_div]

theorem weight_sq_sum (hu : ∀ j, 0 < u j) (hR : 0 < R) :
    (∑ j ∈ Finset.range R, weight u R j ^ 2) = 1 := by
  simp_rw [weight_sq hu hR]
  rw [← Finset.sum_div]
  exact div_self (mass_pos hu hR).ne'

theorem weight_sq_le (hu : ∀ j, 0 < u j) (hR : 0 < R) (j : ℕ) :
    weight u R j ^ 2 ≤ u j / mass u R := by
  rw [weight_sq hu hR]
  apply div_le_div_of_nonneg_right _ (mass_pos hu hR).le
  rw [div_le_iff₀ (prefixSum_succ_pos hu j), prefixSum_succ, sq]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (prefixSum_nonneg hu j)) (hu j).le

private theorem sum_raw_le (hu : ∀ j, 0 < u j) (j : ℕ) :
    (∑ i ∈ Finset.range j, u i / Real.sqrt (prefixSum u (i + 1))) ≤ 2 * Real.sqrt (prefixSum u j) := by
  induction j with
  | zero => simp [prefixSum]
  | succ j ih =>
    have hn := Real.sqrt_pos.mpr (prefixSum_succ_pos hu j)
    have hstep : u j / Real.sqrt (prefixSum u (j + 1)) ≤
        2 * (Real.sqrt (prefixSum u (j + 1)) - Real.sqrt (prefixSum u j)) := by
      rw [div_le_iff₀ hn]
      nlinarith [Real.sq_sqrt (prefixSum_nonneg hu j), Real.sq_sqrt (prefixSum_succ_pos hu j).le,
        prefixSum_succ u j, sq_nonneg (Real.sqrt (prefixSum u (j + 1)) - Real.sqrt (prefixSum u j))]
    rw [Finset.sum_range_succ]
    linarith

theorem weight_row_lt (hu : ∀ j, 0 < u j) (hR : 0 < R) (j : ℕ) :
    weight u R j * (∑ i ∈ Finset.range j, weight u R i) < 2 * u j / mass u R := by
  have hH := mass_pos hu hR
  have hU := Real.sqrt_pos.mpr (prefixSum_succ_pos hu j)
  have hsplit (i : ℕ) : weight u R i =
      (u i / Real.sqrt (prefixSum u (i + 1))) / Real.sqrt (mass u R) := by
    rw [weight, Real.sqrt_mul (prefixSum_succ_pos hu i).le, div_div]
  have hlt : (∑ i ∈ Finset.range j, u i / Real.sqrt (prefixSum u (i + 1))) <
      2 * Real.sqrt (prefixSum u (j + 1)) := by
    apply (sum_raw_le hu j).trans_lt
    apply mul_lt_mul_of_pos_left _ (by norm_num)
    apply Real.sqrt_lt_sqrt (prefixSum_nonneg hu j)
    rw [prefixSum_succ]
    linarith [hu j]
  simp_rw [hsplit]
  rw [← Finset.sum_div, div_mul_div_comm, Real.mul_self_sqrt hH.le, div_lt_div_iff_of_pos_right hH]
  calc
    _ < (u j / Real.sqrt (prefixSum u (j + 1))) * (2 * Real.sqrt (prefixSum u (j + 1))) :=
      mul_lt_mul_of_pos_left hlt (div_pos (hu j) hU)
    _ = _ := by field_simp [hU.ne'] <;> ring

theorem sample_scaled_row_le {b : ℕ → ℝ} (hb : ∀ k, 0 < b k) (ell : ℕ)
    (hR : 0 < R) {P : ℝ} (hP : 0 ≤ P) (hH : 2 * P ≤ mass (sample b ell) R) (j : ℕ) :
    P * (weight (sample b ell) R j * ∑ i ∈ Finset.range j, weight (sample b ell) R i) ≤
      b (ell + 4 * (j + 1)) := by
  let v := sample b ell
  have hv (i : ℕ) : 0 < v i := hb _
  change P * (weight v R j * _) ≤ v j
  refine (mul_le_mul_of_nonneg_left (weight_row_lt hv hR j).le hP).trans ?_
  rw [← mul_div_assoc, div_le_iff₀ (mass_pos hv hR)]
  nlinarith [mul_le_mul_of_nonneg_right hH (hv j).le]

/-- The analytic polynomial with arbitrary real amplitudes and its square. -/
def analytic (R : ℕ) (a : ℕ → ℝ) : Spectrum :=
  ∑ j ∈ Finset.range R, AddMonoidAlgebra.single (frequency j : ℤ) (a j)

def square (R : ℕ) (a : ℕ → ℝ) : Spectrum := Laurent.autocorrelation (analytic R a)
def factor (u : ℕ → ℝ) (R : ℕ) : Spectrum := square R (weight u R)

private theorem invert_single (n : ℤ) (c : ℝ) :
    LaurentPolynomial.invert (AddMonoidAlgebra.single n c : Spectrum) =
      AddMonoidAlgebra.single (-n) c :=
  AddMonoidAlgebra.domCongr_single (R := ℝ) (AddEquiv.neg ℤ) n c

theorem square_eq_sum (R : ℕ) (a : ℕ → ℝ) :
    square R a = ∑ j ∈ Finset.range R, ∑ i ∈ Finset.range R,
      AddMonoidAlgebra.single ((frequency j : ℤ) - frequency i) (a j * a i) := by
  unfold square Laurent.autocorrelation analytic
  rw [Finset.sum_mul]
  simp only [map_sum, invert_single, Finset.mul_sum, AddMonoidAlgebra.single_mul_single, sub_eq_add_neg]

theorem coeff_square (R : ℕ) (a : ℕ → ℝ) (k : ℤ) :
    (square R a).coeff k = ∑ j ∈ Finset.range R, ∑ i ∈ Finset.range R,
      if (frequency j : ℤ) - frequency i = k then a j * a i else 0 := by
  rw [square_eq_sum]
  simp only [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply]

theorem square_coeff_zero (R : ℕ) (a : ℕ → ℝ) :
    (square R a).coeff 0 = ∑ j ∈ Finset.range R, a j ^ 2 := by
  rw [coeff_square]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hd (i : ℕ) : (frequency j : ℤ) - frequency i = 0 ↔ i = j := by
    rw [sub_eq_zero, Nat.cast_inj, frequency_strictMono.injective.eq_iff]
    exact eq_comm
  simp only [hd, Finset.sum_ite_eq', hj, ite_true, sq]

theorem factor_coeff_zero (hu : ∀ j, 0 < u j) (hR : 0 < R) : (factor u R).coeff 0 = 1 :=
  (square_coeff_zero R _).trans (weight_sq_sum hu hR)

theorem square_even (R : ℕ) (a : ℕ → ℝ) : Laurent.CoeffEven (square R a) :=
  Laurent.coeffEven_autocorrelation _

theorem square_eval_nonneg (R : ℕ) (a : ℕ → ℝ) (t : Torus) : 0 ≤ (Laurent.eval (square R a) t).re :=
  Laurent.re_eval_autocorrelation_nonneg _ _

theorem square_coeff_nonneg (R : ℕ) (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i) :
    Laurent.CoeffNonneg (square R a) := by
  intro k
  rw [coeff_square]
  refine Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun i _ ↦ ?_
  split <;> first | exact mul_nonneg (ha _) (ha _) | exact le_rfl

theorem within_square (R : ℕ) (a : ℕ → ℝ) : Within (square R a) (frequency R) := by
  intro k hk
  by_contra h
  apply (Finsupp.mem_support_iff.mp hk)
  rw [coeff_square]
  refine Finset.sum_eq_zero fun j hj ↦ Finset.sum_eq_zero fun i hi ↦ ?_
  have hj' := frequency_strictMono.monotone (Finset.mem_range.mp hj).le
  have hi' := frequency_strictMono.monotone (Finset.mem_range.mp hi).le
  refine ite_eq_right (fun he ↦ h ?_)
  rw [← he, abs_le]
  constructor <;> omega

theorem coeff_square_lag (a : ℕ → ℝ) {i j : ℕ} (hij : i < j) (hj : j < R) :
    (square R a).coeff ((frequency j : ℤ) - frequency i) = a j * a i := by
  have hf := frequency_strictMono hij
  have hpair (v w : ℕ) :
      (frequency v : ℤ) - frequency w = (frequency j : ℤ) - frequency i ↔ v = j ∧ w = i := by
    constructor
    · intro h
      have hwv := frequency_strictMono.lt_iff_lt.mp (show frequency w < frequency v by omega)
      obtain ⟨hw, hv⟩ := lag_injective hwv hij (by omega)
      exact ⟨hv, hw⟩
    · rintro ⟨rfl, rfl⟩
      rfl
  rw [coeff_square, Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr hj)]
  · simp [hpair, hij.trans hj]
  · intro v _ hv
    exact Finset.sum_eq_zero fun w _ ↦ by simp [hpair, hv]

theorem row_eq_sum_coeff (a : ℕ → ℝ) {j : ℕ} (hj : j < R) :
    (∑ i ∈ Finset.range j, (square R a).coeff ((frequency j : ℤ) - frequency i)) =
      a j * ∑ i ∈ Finset.range j, a i := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i hi ↦ coeff_square_lag a (Finset.mem_range.mp hi) hj

private theorem coeff_diff (a : ℕ → ℝ) {i j : ℕ} (hi : i < R) (hj : j < R) (h : i ≠ j) :
    (square R a).coeff ((frequency j : ℤ) - frequency i) = a j * a i := by
  rcases lt_or_gt_of_ne h with hij | hji
  · exact coeff_square_lag a hij hj
  · rw [← square_even R a ((frequency j : ℤ) - frequency i), neg_sub, coeff_square_lag a hji hi,
      mul_comm]

/-- Exact second moment. Only diagonal pairs require a correction to the
two copies of the squared sum of squared amplitudes. -/
theorem square_second_eq (R : ℕ) (a : ℕ → ℝ) (h : (∑ i ∈ Finset.range R, a i ^ 2) = 1) :
    ((square R a) ^ 2).coeff 0 = 2 - ∑ i ∈ Finset.range R, a i ^ 4 := by
  have hz := (square_coeff_zero R a).trans h
  have hneg (k : ℤ) : (square R a).coeff (-k) = (square R a).coeff k := square_even R a k
  have row (j : ℕ) (hj : j ∈ Finset.range R) :
      (∑ i ∈ Finset.range R, (square R a).coeff ((frequency j : ℤ) - frequency i) * (a j * a i)) =
        a j ^ 2 + (a j ^ 2 - a j ^ 4) := by
    calc
      _ = ∑ i ∈ Finset.range R, (a j ^ 2 * a i ^ 2 + if i = j then a j ^ 2 - a j ^ 4 else 0) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        by_cases hij : i = j
        · subst i
          rw [sub_self, hz, ite_eq_left rfl]
          ring
        · rw [coeff_diff a (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) hij, ite_eq_right hij]
          ring
      _ = _ := by simp only [Finset.sum_add_distrib, ← Finset.mul_sum, h, mul_one,
        Finset.sum_ite_eq', hj, ite_true]
  calc
    _ = (square R a * (∑ j ∈ Finset.range R, ∑ i ∈ Finset.range R,
          AddMonoidAlgebra.single ((frequency j : ℤ) - frequency i) (a j * a i))).coeff 0 := by
      rw [← square_eq_sum, sq]
    _ = ∑ j ∈ Finset.range R, (a j ^ 2 + (a j ^ 2 - a j ^ 4)) := by
      simp only [Finset.mul_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
        AddMonoidAlgebra.coeff_mul_single_apply, zero_add, hneg]
      exact Finset.sum_congr rfl row
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, h]; ring

theorem factor_second_eq (hu : ∀ j, 0 < u j) (hR : 0 < R) :
    ((factor u R) ^ 2).coeff 0 = 2 - ∑ j ∈ Finset.range R, weight u R j ^ 4 :=
  square_second_eq R _ (weight_sq_sum hu hR)

theorem factor_second_bounds (hu : ∀ j, 0 < u j) (hR : 0 < R)
    (hcap : ∀ j ∈ Finset.range R, 4 * u j ≤ mass u R) :
    (7 / 4 : ℝ) ≤ ((factor u R) ^ 2).coeff 0 ∧ ((factor u R) ^ 2).coeff 0 ≤ 2 := by
  have cap (j : ℕ) (hj : j ∈ Finset.range R) : weight u R j ^ 2 ≤ 1 / 4 := by
    apply (weight_sq_le hu hR j).trans
    rw [div_le_iff₀ (mass_pos hu hR)]
    linarith [hcap j hj]
  have hd : (∑ j ∈ Finset.range R, weight u R j ^ 4) ≤ 1 / 4 := calc
    _ ≤ ∑ j ∈ Finset.range R, (1 / 4 : ℝ) * weight u R j ^ 2 := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      simpa only [← pow_add] using mul_le_mul_of_nonneg_right (cap j hj) (sq_nonneg (weight u R j))
    _ = _ := by rw [← Finset.mul_sum, weight_sq_sum hu hR, mul_one]
  rw [factor_second_eq hu hR]
  constructor
  · linarith
  · exact sub_le_self _ (Finset.sum_nonneg fun j _ ↦ pow_nonneg (weight_pos hu hR j).le _)

private def tupleWeight {R k : ℕ} (a : ℕ → ℝ) (v : Fin k → Fin R) : ℝ := ∏ i, a (v i).val

private theorem analytic_pow (R k : ℕ) (a : ℕ → ℝ) :
    analytic R a ^ k = ∑ v : Fin k → Fin R,
      AddMonoidAlgebra.single (tupleFrequency v : ℤ) (tupleWeight a v) := by
  classical
  rw [analytic, ← Fin.sum_univ_eq_sum_range, Fintype.sum_pow]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [AddMonoidAlgebra.prod_single]
  simp [tupleFrequency, tupleWeight, Nat.cast_sum]

/-- The base-16 fiber bound applies to arbitrary real amplitudes. -/
theorem square_moment_le_factorial (a : ℕ → ℝ) (h : (∑ i ∈ Finset.range R, a i ^ 2) = 1)
    {k : ℕ} (hk : k < 16) : ((square R a) ^ k).coeff 0 ≤ k.factorial := by
  classical
  have heq {v w : Fin k → Fin R} (hf : tupleFrequency v = tupleFrequency w) :
      tupleWeight a v = tupleWeight a w := by
    have hv := ((tuple_perm_of_frequency hk hf).map (fun i : Fin R ↦ a i.val)).prod_eq
    simpa [tupleWeight, List.map_ofFn, List.prod_ofFn, Function.comp_def] using hv
  have hs : (∑ v : Fin k → Fin R, tupleWeight a v ^ 2) = 1 := by
    have hn : (∑ i : Fin R, a i.val ^ 2) = 1 :=
      (Fin.sum_univ_eq_sum_range (fun i ↦ a i ^ 2) R).trans h
    calc
      _ = ∑ v : Fin k → Fin R, ∏ i, a (v i).val ^ 2 := by
        exact Finset.sum_congr rfl fun v _ ↦
          (Finset.prod_pow Finset.univ 2 (fun i : Fin k ↦ a (v i).val)).symm
      _ = (∑ i : Fin R, a i.val ^ 2) ^ k := (Fintype.sum_pow (fun i : Fin R ↦ a i.val ^ 2) k).symm
      _ = 1 := by rw [hn, one_pow]
  rw [square, Laurent.autocorrelation, mul_pow, ← map_pow, analytic_pow, Finset.sum_mul]
  simp only [map_sum, invert_single, Finset.mul_sum, AddMonoidAlgebra.single_mul_single,
    AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  calc
    _ = ∑ v : Fin k → Fin R, ((wordFiber R k (tupleFrequency v)).card : ℝ) * tupleWeight a v ^ 2 := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      calc
        _ = ∑ w ∈ wordFiber R k (tupleFrequency v), tupleWeight a v ^ 2 := by
          rw [wordFiber, Finset.sum_filter]
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          by_cases hf : tupleFrequency w = tupleFrequency v
          · simp [hf, heq hf, sq]
          · have hn : (tupleFrequency v : ℤ) + -(tupleFrequency w : ℤ) ≠ 0 := by omega
            simp [hf, hn]
        _ = _ := by simp
    _ ≤ ∑ v : Fin k → Fin R, (k.factorial : ℝ) * tupleWeight a v ^ 2 := by
      refine Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      exact_mod_cast frequency_fiber_card (R := R) hk (tupleFrequency v)
    _ = _ := by rw [← Finset.mul_sum, hs, mul_one]

theorem factor_third_le (hu : ∀ j, 0 < u j) (hR : 0 < R) : ((factor u R) ^ 3).coeff 0 ≤ 6 := by
  simpa only [factor, show (3 : ℕ).factorial = 6 by decide, Nat.cast_ofNat] using
    square_moment_le_factorial (weight u R) (weight_sq_sum hu hR) (k := 3) (by decide)

/-- Haar moments in the real-valued form used by the singularity test. -/
theorem integral_factor_pow (u : ℕ → ℝ) (R k : ℕ) :
    (∫ t, (Laurent.eval (factor u R) t).re ^ k ∂haar) = ((factor u R) ^ k).coeff 0 := by
  apply Complex.ofReal_inj.mp
  rw [← integral_complex_ofReal]
  calc
    _ = ∫ t, Laurent.eval ((factor u R) ^ k) t ∂haar := by
      apply integral_congr_ae
      exact Eventually.of_forall fun t ↦ by
        simp only [Complex.ofReal_pow, (square_even R (weight u R)).ofReal_re_eval, Laurent.eval_pow, factor]
    _ = _ := Laurent.integral_eval _

private theorem block_unique {k b : ℕ} {x : ℤ} (hk : InDyadicBlock k x) (hb : InDyadicBlock b x) :
    k = b := by
  have sep {i j : ℕ} (hij : i < j) : (2 : ℤ) ^ (i + 1) ≤ 2 ^ j :=
    pow_le_pow_right₀ (by decide) hij
  rcases lt_trichotomy k b with h | h | h
  · exact False.elim ((hk.2.trans_le ((sep h).trans hb.1)).false)
  · exact h
  · exact False.elim ((hb.2.trans_le ((sep h).trans hk.1)).false)

private theorem lag_mem_block (k j i : ℕ) :
    InDyadicBlock k ((frequency j : ℤ) - frequency i) ↔ i < j ∧ k = 4 * j + 3 := by
  by_cases hij : i < j
  · obtain ⟨lo, hi⟩ := lag_bounds hij
    have hm : frequency j - frequency i ∈ dyadicBlock (4 * j + 3) :=
      Finset.mem_Ico.mpr ⟨lo.le, hi⟩
    have hb := (mem_dyadicBlock_iff_int _ _).mp hm
    rw [Nat.cast_sub (frequency_strictMono hij).le] at hb
    exact ⟨fun h ↦ ⟨hij, block_unique h hb⟩, fun h ↦ h.2.symm ▸ hb⟩
  · have hle := frequency_strictMono.monotone (Nat.le_of_not_gt hij)
    constructor
    · intro h
      have hpos := (show (0 : ℤ) < 2 ^ k by positivity).trans_le h.1
      omega
    · exact fun h ↦ False.elim (hij h.1)

private theorem block_sum {ι : Type*} (s : Finset ι) (f : ι → Spectrum) (k : ℕ) :
    spectrumBlockSum (∑ i ∈ s, f i) k = ∑ i ∈ s, spectrumBlockSum (f i) k := by
  simp only [spectrumBlockSum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  rw [Finset.sum_comm]

private theorem block_single (v : ℤ) (a : ℝ) (k : ℕ) :
    spectrumBlockSum (AddMonoidAlgebra.single v a) k = if InDyadicBlock k v then a else 0 := by
  by_cases hv : 0 ≤ v
  · lift v to ℕ using hv with n
    simp only [spectrumBlockSum, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
      Nat.cast_inj, Finset.sum_ite_eq, mem_dyadicBlock_iff_int]
  · have hz (n : ℕ) : v ≠ (n : ℤ) := by omega
    have hm : ¬ InDyadicBlock k v := fun h ↦ hv ((by positivity : (0 : ℤ) ≤ 2 ^ k).trans h.1)
    simp only [spectrumBlockSum, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
      hz, hm, ↓reduceIte, Finset.sum_const_zero]

theorem square_blockSum (R : ℕ) (a : ℕ → ℝ) (k : ℕ) :
    spectrumBlockSum (square R a) k = ∑ j ∈ Finset.range R,
      if k = 4*j+3 then a j * ∑ i ∈ Finset.range j, a i else 0 := by
  classical
  rw [square_eq_sum]
  simp only [block_sum, block_single, lag_mem_block]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  by_cases hk : k = 4*j+3
  · have htest (i : ℕ) : (i < j ∧ k = 4*j+3) ↔ i < j := ⟨And.left, fun hi ↦ ⟨hi, hk⟩⟩
    simp only [htest, ite_eq_left hk]
    rw [← Finset.sum_filter]
    have hf : (Finset.range R).filter (fun i ↦ i < j) = Finset.range j := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      have := Finset.mem_range.mp hj
      omega
    rw [hf, Finset.mul_sum]
  · simp [hk]

theorem factor_blockSum_row (u : ℕ → ℝ) {R j : ℕ} (hj : j < R) :
    spectrumBlockSum (factor u R) (4*j+3) =
      weight u R j * ∑ i ∈ Finset.range j, weight u R i := by
  rw [factor, square_blockSum]
  have he (v : ℕ) : 4*j+3 = 4*v+3 ↔ v = j := by omega
  simp only [he, Finset.sum_ite_eq', Finset.mem_range.mpr hj, ite_true]

theorem sample_factor_blockSum_le {b : ℕ → ℝ} (hb : ∀ k, 0 < b k) (ell : ℕ)
    {j R : ℕ} (hj : j < R) {P : ℝ} (hP : 0 ≤ P) (hH : 2 * P ≤ mass (sample b ell) R) :
    P * spectrumBlockSum (factor (sample b ell) R) (4*j+3) ≤ b (ell + 4*(j+1)) := by
  rw [factor_blockSum_row _ hj]
  exact sample_scaled_row_le hb ell (by omega) hP hH j

theorem sample_second_bounds {b : ℕ → ℝ} (hb : ∀ k, 0 < b k) (hm : Antitone b)
    (ell : ℕ) (hR : 0 < R) (hH : 4 * b 0 ≤ mass (sample b ell) R) :
    (7 / 4 : ℝ) ≤ ((factor (sample b ell) R) ^ 2).coeff 0 ∧
      ((factor (sample b ell) R) ^ 2).coeff 0 ≤ 2 := by
  apply factor_second_bounds (fun j ↦ hb (ell + 4*(j+1))) hR
  intro j _
  exact (mul_le_mul_of_nonneg_left (hm (Nat.zero_le (ell + 4*(j+1)))) (by norm_num : (0 : ℝ) ≤ 4)).trans hH

theorem integral_factor (hu : ∀ j, 0 < u j) (hR : 0 < R) :
    (∫ t, (Laurent.eval (factor u R) t).re ∂haar) = 1 := by
  simpa only [pow_one, factor_coeff_zero hu hR] using integral_factor_pow u R 1

theorem integral_factor_sq (hu : ∀ j, 0 < u j) (hR : 0 < R) :
    (∫ t, (Laurent.eval (factor u R) t).re ^ 2 ∂haar) = 2 - ∑ j ∈ Finset.range R, weight u R j ^ 4 :=
  (integral_factor_pow u R 2).trans (factor_second_eq hu hR)

theorem eval_square (R : ℕ) (a : ℕ → ℝ) (t : Torus) :
    Laurent.eval (square R a) t =
      ((‖∑ j ∈ Finset.range R, (a j : ℂ) * fourier (frequency j : ℤ) t‖ ^ 2 : ℝ) : ℂ) := by
  simp only [square, Laurent.eval_autocorrelation, analytic, Laurent.eval_sum, Laurent.eval_single]

theorem square_amplitude (R : ℕ) : square R (amplitude R) = lacunarySquare R := rfl

end Holland.Counterexample.EnvelopeFactor
