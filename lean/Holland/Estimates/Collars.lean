-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Holland.Estimates.FourierPolynomial

/-! # Separation of signed frequencies for the mod-four product test -/

@[expose] public noncomputable section
namespace Holland.Estimates

def band (k : ℕ) (m : ℤ) : Prop := (2:ℤ)^k ≤ |m| ∧ |m| < 2 * (2:ℤ)^k

def collar (k : ℕ) (m : ℤ) : Prop := (2:ℤ)^k ≤ 2*|m| ∧ |m| < 4 * (2:ℤ)^k

theorem band_collar {k : ℕ} {m : ℤ} (h : band k m) : collar k m := by
  obtain ⟨a,b⟩ := h
  have hpos : 0 < (2:ℤ)^k := by positivity
  constructor <;> omega

private theorem grow_four {j k : ℕ} (h : j+4 ≤ k) : 16*(2:ℤ)^j ≤ 2^k := by
  calc
    _ = (2:ℤ)^(j+4) := by rw [pow_add]; ring
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) h

theorem collars_disjoint {j k : ℕ} (h : j+4 ≤ k) {m : ℤ} (hm : collar j m) :
    ¬ collar k m := by
  obtain ⟨_,hj⟩ := hm
  intro h'
  have hk := h'.1
  have := grow_four h
  have ht : 0 < (2:ℤ)^j := by positivity
  omega

theorem add_lower_collar {j k : ℕ} {m r : ℤ} (hjk : j+4 ≤ k)
    (hm : band k m) (hr : collar j r) : collar k (m+r) := by
  obtain ⟨hm₁,hm₂⟩ := hm
  have hr₂ := hr.2
  have hg := grow_four hjk
  have ht : 0 < (2:ℤ)^k := by positivity
  have hab : |m+r| ≤ |m|+|r| := abs_add_le .. 
  have hrev : |m| ≤ |m+r|+|r| := by simpa using abs_add_le (m+r) (-r)
  constructor <;> omega

def separated (I : Finset ℕ) : Prop := ∀ i ∈ I, ∀ j ∈ I, i < j → i+4 ≤ j

theorem separated_of_residue (I : Finset ℕ) (a : ℕ) (h : ∀ i ∈ I, i%4 = a) : separated I := by
  intro i hi j hj hij
  have := h i hi
  have := h j hj
  omega

theorem separated_subset {I J : Finset ℕ} (h : separated I) (hJ : J ⊆ I) : separated J :=
  fun i hi j hj => h i (hJ hi) j (hJ hj)

def defect (U : ℕ → Poly) (I : Finset ℕ) : Poly := 1 - ∏ k ∈ I, (1 - U k)

theorem defect_empty (U : ℕ → Poly) : defect U ∅ = 0 := by simp [defect]

theorem defect_insert (U : ℕ → Poly) {k : ℕ} {s : Finset ℕ} (hk : k ∉ s) :
    defect U (insert k s) = defect U s + U k - U k * defect U s := by
  rw [defect, Finset.prod_insert hk]
  unfold defect
  ring

theorem shifted_support (p q : Poly) (k : ℕ) (s : Finset ℕ)
    (hs : ∀ j ∈ s, j+4 ≤ k)
    (hp : ∀ m ∈ p.coeff.support, band k m)
    (hq : ∀ m ∈ q.coeff.support, ∃ j ∈ s, collar j m)
    {m : ℤ} (hm : (p*q).coeff m ≠ 0) : collar k m := by
  obtain ⟨x,hx,hy⟩ := nonzero_coeff_mul p q m hm
  obtain ⟨j,hj,hcol⟩ := hq (m-x) hy
  simpa using add_lower_collar (hs j hj) (hp x hx) hcol

/-- The coefficients of the whole nonconstant product obey a uniform bound.
The proof groups all orders with the same greatest block together. -/
theorem defect_bounds (U : ℕ → Poly) (α : ℝ) (ha : 0 ≤ α) (I : Finset ℕ)
    (hsep : separated I)
    (hband : ∀ k ∈ I, ∀ m ∈ (U k).coeff.support, band k m)
    (hmass : ∀ k ∈ I, mass (U k) ≤ 1/8)
    (hpeak : ∀ k ∈ I, ∀ m, ‖(U k).coeff m‖ ≤ α/2) :
    (∀ m ∈ (defect U I).coeff.support, ∃ k ∈ I, collar k m) ∧
      (∀ m, ‖(defect U I).coeff m‖ ≤ 4*α/7) := by
  classical
  induction I using Finset.induction_on_max with
  | empty =>
    simp only [defect_empty]
    constructor
    · intro m hm
      simpa using hm
    · intro m
      simp
      positivity
  | insert k s hmax ih =>
    have hsub : s ⊆ insert k s := Finset.subset_insert _ _
    have hk : k ∉ s := fun h => (lt_irrefl k) (hmax k h)
    have hk' := Finset.mem_insert_self k s
    obtain ⟨hD,pD⟩ := ih (separated_subset hsep hsub)
      (fun j hj => hband j (hsub hj)) (fun j hj => hmass j (hsub hj))
      (fun j hj => hpeak j (hsub hj))
    have gap (j : ℕ) (hj : j ∈ s) : j+4 ≤ k := hsep j (hsub hj) k hk' (hmax j hj)
    let D := defect U s
    have hc {m : ℤ} (hn : (U k * D).coeff m ≠ 0) : collar k m :=
      shifted_support (U k) D k s gap (hband k hk') hD hn
    have expanded (m : ℤ) : (defect U (insert k s)).coeff m =
        D.coeff m + (U k).coeff m - (U k * D).coeff m := by
      rw [defect_insert U hk]
      rfl
    have localZero {m : ℤ} (hn : ¬ collar k m) :
        (U k).coeff m = 0 ∧ (U k * D).coeff m = 0 := by
      constructor
      · by_contra h
        exact hn (band_collar (hband k hk' m (Finsupp.mem_support_iff.mpr h)))
      · by_contra h
        exact hn (hc h)
    constructor
    · intro m hm
      by_cases hc' : collar k m
      · exact ⟨k,hk',hc'⟩
      · obtain ⟨hz,hp⟩ := localZero hc'
        have hn := Finsupp.mem_support_iff.mp hm
        rw [expanded, hz, hp, add_zero, sub_zero] at hn
        obtain ⟨j,hj,hh⟩ := hD m (Finsupp.mem_support_iff.mpr hn)
        exact ⟨j,hsub hj,hh⟩
    · intro m
      rw [expanded]
      by_cases hc' : collar k m
      · have hz : D.coeff m = 0 := by
          by_contra hn
          obtain ⟨j,hj,h⟩ := hD m (Finsupp.mem_support_iff.mpr hn)
          exact collars_disjoint (gap j hj) h hc'
        rw [hz, zero_add]
        have bound := coeff_mul_bound (U k) D m (4*α/7) pD
        have hb := mul_le_mul_of_nonneg_right (hmass k hk') (show 0 ≤ 4*α/7 by positivity)
        exact (norm_sub_le _ _).trans (by linarith [hpeak k hk' m])
      · obtain ⟨hz,hp⟩ := localZero hc'
        simpa [hz,hp] using pD m

end Holland.Estimates
