-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Holland.Paper.Claims
public import Mathlib.Data.Set.Card
import Mathlib.Tactic

/-! # From finite block tests to an arbitrary index set in Proposition 5.1 -/

@[expose] public noncomputable section
namespace Holland.Estimates
open MeasureTheory Set Holland.Paper

theorem level_finite_blocks (μ : Measure Torus) (J : Finset ℕ) (δ : ℝ) :
    (level μ (J : Set ℕ) δ).Finite := by
  apply (J.biUnion dyadicBlock).finite_toSet.subset
  rintro n ⟨⟨k,hk,hn⟩,_⟩
  exact Finset.mem_biUnion.mpr ⟨k,hk,hn⟩

/-- Every finite collection of heavy frequencies is represented by finitely many
of the original blocks. Each frequency retains its actual Fourier threshold. -/
theorem extract_blocks (μ : Measure Torus) {I : Set ℕ} {δ : ℝ} (S : Finset ℕ)
    (hS : (S : Set ℕ) ⊆ level μ I δ) :
    ∃ J : Finset ℕ, (J : Set ℕ) ⊆ I ∧ (S : Set ℕ) ⊆ level μ (J : Set ℕ) δ := by
  classical
  let block (n : ↥S) := (hS n.property).1.choose
  have spec (n : ↥S) : block n ∈ I ∧ n.val ∈ dyadicBlock (block n) :=
    (hS n.property).1.choose_spec
  let J := S.attach.image block
  refine ⟨J, ?_, ?_⟩
  · rintro k hk
    obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hk
    exact (spec n).1
  · intro n hn
    let i : ↥S := ⟨n,hn⟩
    exact ⟨⟨block i, Finset.mem_image.mpr ⟨i,Finset.mem_attach _ _,rfl⟩,(spec i).2⟩,
      (hS hn).2⟩

theorem finite_of_bounded_subsets {α : Type*} (s : Set α) (C : ℝ)
    (h : ∀ t : Finset α, (t : Set α) ⊆ s → (t.card : ℝ) ≤ C) :
    s.Finite ∧ (s.ncard : ℝ) ≤ C := by
  classical
  have hs : s.Finite := by
    by_contra hinf
    obtain ⟨k,hk⟩ := exists_nat_gt C
    obtain ⟨t, hts, ht, hcard⟩ := Set.Infinite.exists_subset_ncard_eq hinf k
    have he := h ht.toFinset (by simpa using hts)
    rw [← Set.ncard_eq_toFinset_card t ht, hcard] at he
    linarith
  refine ⟨hs, ?_⟩
  rw [Set.ncard_eq_toFinset_card s hs]
  exact h hs.toFinset (by simp)

theorem localWeak_of_finite (strong : ∀ (μ : Measure Torus), IsProbabilityMeasure μ →
    ∀ (J : Finset ℕ) (w δ : ℝ), 0 < w → 0 < δ → (∀ k ∈ J, collarSum μ k ≤ w) →
      ((level μ (J : Set ℕ) δ).ncard : ℝ) < 56*w/δ^2) : LocalWeak := by
  intro μ hμ I w δ hw hd hi
  have uniform (S : Finset ℕ) (hS : (S : Set ℕ) ⊆ level μ I δ) :
      (S.card : ℝ) ≤ 56*w/δ^2 := by
    obtain ⟨J,hJI,hSJ⟩ := extract_blocks μ S hS
    have h := Set.ncard_le_ncard hSJ (level_finite_blocks μ J δ)
    have hcard : S.card ≤ (level μ (J : Set ℕ) δ).ncard := by simpa using h
    exact (Nat.cast_le.mpr hcard).trans (strong μ hμ J w δ hw hd (fun k hk => hi k (hJI hk))).le
  obtain ⟨hf,hb⟩ := finite_of_bounded_subsets _ _ uniform
  refine ⟨hf,hb, ?_⟩
  intro hfin
  simpa using strong μ hμ hfin.toFinset w δ hw hd (fun k hk => hi k (by simpa using hk))

end Holland.Estimates
