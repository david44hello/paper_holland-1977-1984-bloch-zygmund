-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Holland.Counterexample.Lacunary
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.List.Permutation
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-! # Multiplicities of sums of lacunary frequencies -/

@[expose] public section

namespace Holland.Counterexample

def wordCode {R : ℕ} (l : List (Fin R)) : ℕ :=
  (l.map (fun i => (16:ℕ)^i.val)).sum

private theorem count_digits {R : ℕ} (l : List (Fin R)) :
    ∑ j : Fin R, 16^j.val * l.count j = wordCode l := by
  induction l with
  | nil => simp [wordCode]
  | cons i l ih =>
    simp only [List.count_cons, Nat.mul_add, Finset.sum_add_distrib]
    simp [wordCode, mul_ite, add_comm, BEq.beq, decide_eq_true_eq]
    exact ih

private theorem digits_code {R : ℕ} (l : List (Fin R)) :
    Nat.ofDigits 16 (List.ofFn fun j => l.count j) = wordCode l := by
  rw [← count_digits l]
  simp only [Nat.ofDigits_eq_sum_mapIdx, List.mapIdx_eq_ofFn, List.get_ofFn,
    List.length_ofFn, Fin.val_cast, List.sum_ofFn, Fin.cast_cast, Fin.cast_eq_self]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

theorem word_perm_of_code {R : ℕ} {l m : List (Fin R)} (hl : l.length < 16)
    (hm : m.length < 16) (h : wordCode l = wordCode m) : l.Perm m := by
  have bound (s : List (Fin R)) (hs : s.length < 16) :
      ∀ d ∈ List.ofFn (fun j => s.count j), d < 16 := by
    intro d hd
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hd
    exact (List.count_le_length).trans_lt hs
  have eqn := Nat.ofDigits_inj_of_len_eq (by decide : 1 < 16)
    (show (List.ofFn (fun j => l.count j)).length = (List.ofFn (fun j => m.count j)).length by simp)
    (bound l hl) (bound m hm) ((digits_code l).trans (h.trans (digits_code m).symm))
  exact List.perm_iff_count.mpr fun j => congrFun (List.ofFn_inj.mp eqn) j

def tupleFrequency {R k : ℕ} (u : Fin k → Fin R) : ℕ := ∑ i, frequency (u i).val

private theorem frequency_eq_code {R k : ℕ} (u : Fin k → Fin R) :
    tupleFrequency u = 16 * wordCode (List.ofFn u) := by
  simp [tupleFrequency, frequency, wordCode, List.map_ofFn, List.sum_ofFn, pow_succ,
    Finset.mul_sum, Function.comp_def, mul_comm]

theorem tuple_perm_of_frequency {R k : ℕ} (hk : k < 16) {u v : Fin k → Fin R}
    (h : tupleFrequency u = tupleFrequency v) : (List.ofFn u).Perm (List.ofFn v) := by
  apply word_perm_of_code (by simpa) (by simpa)
  rw [frequency_eq_code, frequency_eq_code] at h
  omega

/-- Every individual exponent of a k-fold product has at most k! representations
when k is less than the lacunarity base. -/
theorem frequency_fiber_card {R k : ℕ} (hk : k < 16) (n : ℕ) :
    (Finset.univ.filter (fun u : Fin k → Fin R => tupleFrequency u = n)).card ≤ k.factorial := by
  classical
  let fiber := Finset.univ.filter (fun u : Fin k → Fin R => tupleFrequency u = n)
  change fiber.card ≤ k.factorial
  by_cases h : fiber.Nonempty
  · obtain ⟨u,hu⟩ := h
    let target := (List.ofFn u).permutations.toFinset
    have sub : Set.MapsTo List.ofFn (↑fiber : Set (Fin k → Fin R)) (↑target) := by
      intro v hv
      apply List.mem_toFinset.mpr
      apply List.mem_permutations.mpr
      apply tuple_perm_of_frequency hk
      exact (Finset.mem_filter.mp hv).2.trans (Finset.mem_filter.mp hu).2.symm
    refine (Finset.card_le_card_of_injOn _ sub List.ofFn_injective.injOn).trans ?_
    exact ((List.ofFn u).permutations.toFinset_card_le).trans_eq (by simp [List.length_permutations])
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

end Holland.Counterexample
