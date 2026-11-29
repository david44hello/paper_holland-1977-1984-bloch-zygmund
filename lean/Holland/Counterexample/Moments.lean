-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Holland.Counterexample.Laurent
public import Holland.Counterexample.Digits
import Mathlib.Tactic

/-! # The second and third moments of a normalized lacunary square -/

@[expose] public noncomputable section

namespace Holland.Counterexample

def tupleAmplitude {R k : ℕ} (u : Fin k → Fin R) : ℝ := ∏ i, amplitude R (u i).val

def wordFiber (R k n : ℕ) := Finset.univ.filter (fun u : Fin k → Fin R => tupleFrequency u = n)

private theorem equal_amplitude {R k : ℕ} {u v : Fin k → Fin R} (hk : k < 16)
    (h : tupleFrequency u = tupleFrequency v) : tupleAmplitude u = tupleAmplitude v := by
  have hp := ((tuple_perm_of_frequency hk h).map (fun i : Fin R => amplitude R i.val)).prod_eq
  simpa [tupleAmplitude, List.map_ofFn, List.prod_ofFn, Function.comp_def] using hp

private theorem analytic_power (R k : ℕ) :
    lacunaryAnalytic R ^ k =
      ∑ u : Fin k → Fin R, AddMonoidAlgebra.single (tupleFrequency u : ℤ) (tupleAmplitude u) := by
  classical
  rw [lacunaryAnalytic, ← Fin.sum_univ_eq_sum_range, Fintype.sum_pow]
  apply Finset.sum_congr rfl
  intro u _
  rw [AddMonoidAlgebra.prod_single]
  simp [tupleFrequency, tupleAmplitude, Nat.cast_sum]

private theorem invert_atom (n : ℤ) (a : ℝ) :
    LaurentPolynomial.invert (AddMonoidAlgebra.single n a : Laurent.Poly) =
      AddMonoidAlgebra.single (-n) a :=
  AddMonoidAlgebra.domCongr_single (R := ℝ) (AddEquiv.neg ℤ) n a

/-- Counting the tuples with the same exponent gives the exact moment sum.
All words in a fiber have the same product of harmonic amplitudes. -/
theorem square_moment_count (R k : ℕ) (hk : k < 16) :
    ((lacunarySquare R)^k).coeff 0 =
      ∑ u : Fin k → Fin R, ((wordFiber R k (tupleFrequency u)).card : ℝ) * tupleAmplitude u ^ 2 := by
  classical
  rw [lacunarySquare, Laurent.autocorrelation, mul_pow, ← map_pow, analytic_power, Finset.sum_mul]
  simp only [map_sum, invert_atom, Finset.mul_sum, AddMonoidAlgebra.single_mul_single,
    AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply]
  apply Finset.sum_congr rfl
  intro u _
  calc
    _ = ∑ v ∈ wordFiber R k (tupleFrequency u), tupleAmplitude u ^ 2 := by
      rw [wordFiber, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro v _
      by_cases h : tupleFrequency v = tupleFrequency u
      · simp [h, equal_amplitude hk h, pow_two]
      · have hn : (tupleFrequency u : ℤ) + -(tupleFrequency v : ℤ) ≠ 0 := by omega
        simp [h, hn]
    _ = _ := by simp

theorem tupleAmplitude_sq_sum {R : ℕ} (hR : 0 < R) (k : ℕ) :
    ∑ u : Fin k → Fin R, tupleAmplitude u ^ 2 = 1 := by
  have hn : ∑ j : Fin R, (amplitude R j.val)^2 = 1 := by
    exact (Fin.sum_univ_eq_sum_range (fun i => amplitude R i ^ 2) R).trans (amplitude_sq_sum hR)
  have h := Fintype.sum_pow (fun j : Fin R => amplitude R j.val ^ 2) k
  simpa [tupleAmplitude, Finset.prod_pow, hn] using h.symm

theorem square_moment_upper {R k : ℕ} (hR : 0 < R) (hk : k < 16) :
    ((lacunarySquare R)^k).coeff 0 ≤ k.factorial := by
  rw [square_moment_count R k hk]
  calc
    _ ≤ ∑ u : Fin k → Fin R, (k.factorial : ℝ) * (tupleAmplitude u)^2 := by
      apply Finset.sum_le_sum
      intro u _
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact_mod_cast frequency_fiber_card (R := R) hk (tupleFrequency u)
    _ = _ := by rw [← Finset.mul_sum, tupleAmplitude_sq_sum hR, mul_one]

theorem square_third_le_six {R : ℕ} (hR : 0 < R) : ((lacunarySquare R)^3).coeff 0 ≤ 6 := by
  convert square_moment_upper (k := 3) hR (by decide) using 1 <;> norm_num [Nat.factorial]

private theorem pair_count_lower {R : ℕ} (u : Fin 2 → Fin R) :
    (if u 0 = u 1 then 1 else 2) ≤ (wordFiber R 2 (tupleFrequency u)).card := by
  classical
  have hu : u ∈ wordFiber R 2 (tupleFrequency u) := by simp [wordFiber]
  split
  · exact Finset.card_pos.mpr ⟨_,hu⟩
  · rename_i hne
    let v : Fin 2 → Fin R := ![u 1,u 0]
    have hdiff : u ≠ v := fun h => hne (congrFun h 0)
    have hv : v ∈ wordFiber R 2 (tupleFrequency u) := by
      simp [wordFiber, tupleFrequency, Fin.sum_univ_two, v, add_comm]
    have hsub : ({u,v} : Finset (Fin 2 → Fin R)) ⊆ wordFiber R 2 (tupleFrequency u) :=
      Finset.insert_subset hu (Finset.singleton_subset_iff.mpr hv)
    simpa [hdiff] using Finset.card_le_card hsub

private theorem diagonal_energy (R : ℕ) :
    (∑ u : Fin 2 → Fin R, if u 0 = u 1 then tupleAmplitude u ^ 2 else 0) =
      ∑ i : Fin R, amplitude R i.val ^ 4 := by
  classical
  rw [← (finTwoArrowEquiv (Fin R)).symm.sum_comp, Fintype.sum_prod_type]
  simp [tupleAmplitude, finTwoArrowEquiv_symm_apply, Fin.prod_univ_two, sq]
  exact Finset.sum_congr rfl (fun i _ => by ring)

theorem square_second_lower {R : ℕ} (hR : 0 < R) :
    2 - (harmonicMass R)⁻¹ ≤ ((lacunarySquare R)^2).coeff 0 := by
  classical
  have diag : (∑ i : Fin R, amplitude R i.val ^ 4) ≤ (harmonicMass R)⁻¹ := by
    calc
      _ ≤ ∑ i : Fin R, (harmonicMass R)⁻¹ * (amplitude R i.val)^2 := by
        apply Finset.sum_le_sum
        intro i _
        rw [show amplitude R i.val ^ 4 = (amplitude R i.val ^ 2) * (amplitude R i.val ^ 2) by ring]
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        rw [amplitude_sq hR]
        exact mul_le_of_le_one_right (inv_nonneg.mpr (harmonicMass_pos hR).le)
          (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg i.val (α := ℝ)]))
      _ = _ := by
        rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun i => amplitude R i ^ 2) R,
          amplitude_sq_sum hR, mul_one]
  rw [square_moment_count R 2 (by decide)]
  have rows (u : Fin 2 → Fin R) :
      2 * tupleAmplitude u ^ 2 - (if u 0 = u 1 then tupleAmplitude u ^ 2 else 0) ≤
        ((wordFiber R 2 (tupleFrequency u)).card : ℝ) * tupleAmplitude u ^ 2 := by
    have h := pair_count_lower u
    split_ifs at h ⊢ with he
    · have hc : (1:ℝ) ≤ (wordFiber R 2 (tupleFrequency u)).card := by exact_mod_cast h
      nlinarith [mul_le_mul_of_nonneg_right hc (sq_nonneg (tupleAmplitude u))]
    · have hc : (2:ℝ) ≤ (wordFiber R 2 (tupleFrequency u)).card := by exact_mod_cast h
      simpa using mul_le_mul_of_nonneg_right hc (sq_nonneg (tupleAmplitude u))
  have bound := Finset.sum_le_sum (s := Finset.univ) (fun u _ => rows u)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, tupleAmplitude_sq_sum hR, diagonal_energy] at bound
  linarith

theorem square_second_ge_seven_fourths {R : ℕ} (hR : 0 < R) (hh : 4 ≤ harmonicMass R) :
    7 / 4 ≤ ((lacunarySquare R)^2).coeff 0 := by
  have hi : (harmonicMass R)⁻¹ ≤ 1/4 :=
    by simpa [one_div] using inv_anti₀ (by norm_num : (0:ℝ) < 4) hh
  linarith [square_second_lower hR]

end Holland.Counterexample
