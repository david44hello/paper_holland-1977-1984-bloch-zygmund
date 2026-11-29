-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Holland.Estimates.LocalWeak
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

/-! # Coefficients of each homogeneous part of the local test product -/

@[expose] public noncomputable section
namespace Holland.Estimates
open scoped Classical

/-- The sum of all products using exactly r of the factors in A. -/
def homogeneous (U : ℕ → Poly) (A : Finset ℕ) (r : ℕ) : Poly :=
  ∑ S ∈ A.powersetCard r, ∏ j ∈ S, U j

/-- The paper's alternating expansion of the actual test product. -/
theorem product_by_degree (U : ℕ → Poly) (A : Finset ℕ) :
    ∏ k ∈ A, (1-U k) = ∑ r ∈ Finset.range (A.card+1), (-1:Poly)^r * homogeneous U A r := by
  simp_rw [sub_eq_add_neg]
  rw [Finset.prod_one_add, Finset.sum_powerset]
  apply Finset.sum_congr rfl
  intro r _
  rw [homogeneous, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S hS
  rw [Finset.prod_neg, (Finset.mem_powersetCard.mp hS).2]

private theorem homogeneous_insert (U : ℕ → Poly) {k : ℕ} {A : Finset ℕ} (hk : k ∉ A) (r : ℕ) :
    homogeneous U (insert k A) (r+1) = homogeneous U A (r+1) + U k*homogeneous U A r := by
  have fresh {S : Finset ℕ} {i : ℕ} (hS : S ∈ A.powersetCard i) : k ∉ S :=
    fun h => hk ((Finset.mem_powersetCard.mp hS).1 h)
  have disj : Disjoint (A.powersetCard (r+1)) ((A.powersetCard r).image (insert k)) := by
    refine Finset.disjoint_left.mpr ?_
    intro T hT hT'
    obtain ⟨S,_,rfl⟩ := Finset.mem_image.mp hT'
    exact fresh hT (Finset.mem_insert_self ..)
  unfold homogeneous
  rw [Finset.powersetCard_succ_insert hk,Finset.sum_union disj,Finset.sum_image,
    Finset.mul_sum]
  · congr 1
    exact Finset.sum_congr rfl fun S hS => Finset.prod_insert (fresh hS)
  · intro S hS T hT he
    simpa only [Finset.erase_insert (fresh hS),Finset.erase_insert (fresh hT)] using
      congrArg (fun V : Finset ℕ => V.erase k) he

private theorem collar_index_unique {A : Finset ℕ} (hs : separated A) {i k : ℕ}
    (hi : i ∈ A) (hk : k ∈ A) {m : ℤ} (h₁ : collar i m) (h₂ : collar k m) : i=k := by
  rcases lt_trichotomy i k with h | h | h
  · exact False.elim (collars_disjoint (hs _ hi _ hk h) h₁ h₂)
  · exact h
  · exact False.elim (collars_disjoint (hs _ hk _ hi h) h₂ h₁)

private theorem homogeneous_peak (U : ℕ → Poly) (α : ℝ) (ha : 0 ≤ α) (A : Finset ℕ)
    (hs : separated A) (banded : ∀ k ∈ A, ∀ m ∈ (U k).coeff.support, band k m)
    (small : ∀ k ∈ A, mass (U k) ≤ 1/8)
    (peak : ∀ k ∈ A, ∀ m, ‖(U k).coeff m‖ ≤ α/2) :
    ∀ r m, (homogeneous U A (r+1)).coeff m ≠ 0 →
      ∃ k ∈ A, collar k m ∧ ‖(homogeneous U A (r+1)).coeff m‖ ≤ α/2*(1/8:ℝ)^r ∧
        (0 < r → ‖(homogeneous U A (r+1)).coeff m‖ ≤ mass (U k)*(α/2*(1/8:ℝ)^(r-1))) := by
  induction A using Finset.induction_on_max with
  | empty =>
    intro r m h
    have hempty : (∅ : Finset ℕ).powersetCard (r+1) = ∅ :=
      Finset.powersetCard_eq_empty.mpr (by simp)
    simp [homogeneous,hempty] at h
  | insert k A hmax ih =>
    have sub : A ⊆ insert k A := Finset.subset_insert _ _
    have hk : k ∉ A := fun h => (lt_irrefl k) (hmax k h)
    have hki := Finset.mem_insert_self k A
    have gap (j : ℕ) (hj : j ∈ A) : j+4 ≤ k := hs j (sub hj) k hki (hmax j hj)
    have old := ih (separated_subset hs sub) (fun i hi => banded i (sub hi))
      (fun i hi => small i (sub hi)) (fun i hi => peak i (sub hi))
    intro r m hn
    let t := U k*homogeneous U A r
    have expand : (homogeneous U (insert k A) (r+1)).coeff m =
        (homogeneous U A (r+1)).coeff m + t.coeff m := by
      rw [homogeneous_insert U hk]; rfl
    have located (ht : t.coeff m ≠ 0) : collar k m := by
      cases r with
      | zero =>
        have he : t = U k := by simp [t,homogeneous]
        rw [he] at ht
        exact band_collar (banded k hki m (Finsupp.mem_support_iff.mpr ht))
      | succ r =>
        apply shifted_support (U k) (homogeneous U A (r+1)) k A gap (banded k hki) _ ht
        intro n h
        obtain ⟨i,hi,hc,_⟩ := old r n (Finsupp.mem_support_iff.mp h)
        exact ⟨i,hi,hc⟩
    by_cases ht : t.coeff m = 0
    · rw [expand,ht,add_zero] at hn ⊢
      obtain ⟨i,hi,hc,hp,hl⟩ := old r m hn
      exact ⟨i,sub hi,hc,hp,hl⟩
    · have hc := located ht
      have zero : (homogeneous U A (r+1)).coeff m = 0 := by
        by_contra h
        obtain ⟨i,hi,hc',_⟩ := old r m h
        exact collars_disjoint (gap i hi) hc' hc
      rw [expand,zero,zero_add]
      refine ⟨k,hki,hc,?_⟩
      cases r with
      | zero =>
        exact ⟨by simpa [t,homogeneous] using peak k hki m, by omega⟩
      | succ r =>
        have ub (i : ℤ) : ‖(homogeneous U A (r+1)).coeff i‖ ≤ α/2*(1/8:ℝ)^r := by
          by_cases he : (homogeneous U A (r+1)).coeff i = 0
          · rw [he,norm_zero]; positivity
          · obtain ⟨_,_,_,h,_⟩ := old r i he
            exact h
        have le := coeff_mul_bound (U k) (homogeneous U A (r+1)) m _ ub
        refine ⟨le.trans ?_,fun _ => by simpa using le⟩
        exact (mul_le_mul_of_nonneg_right (small k hki) (by positivity)).trans_eq (by rw [pow_succ]; ring)

/-- Equations (19) and (20) for every subset of blocks in a separated family.
The second conclusion uses the mass bound of the particular block whose collar contains m. -/
theorem homogeneous_bounds (U : ℕ → Poly) (α : ℝ) (N : ℕ → ℝ) (ha : 0 ≤ α)
    (A : Finset ℕ) (hs : separated A) (banded : ∀ k ∈ A, ∀ m ∈ (U k).coeff.support, band k m)
    (small : ∀ k ∈ A, mass (U k) ≤ 1/8) (peak : ∀ k ∈ A, ∀ m, ‖(U k).coeff m‖ ≤ α/2)
    (size : ∀ k ∈ A, mass (U k) ≤ α*N k) (hN : ∀ k ∈ A, 0 ≤ N k)
    (B : Finset ℕ) (hB : B ⊆ A) (r : ℕ) (m : ℤ) :
    ‖(homogeneous U B (r+1)).coeff m‖ ≤ α/2*(1/8:ℝ)^r ∧
      (∀ k ∈ B, collar k m → 0 < r →
        ‖(homogeneous U B (r+1)).coeff m‖ ≤ (α^2/2)*N k*(1/8:ℝ)^(r-1)) := by
  by_cases hz : (homogeneous U B (r+1)).coeff m = 0
  · rw [hz,norm_zero]
    exact ⟨by positivity,fun k hk _ _ => by have := hN k (hB hk); positivity⟩
  have sep := separated_subset hs hB
  obtain ⟨i,hi,hc,hp,hl⟩ := homogeneous_peak U α ha B sep (fun k hk => banded k (hB hk))
    (fun k hk => small k (hB hk)) (fun k hk => peak k (hB hk)) r m hz
  refine ⟨hp,?_⟩
  intro k hk hc' hr
  obtain rfl := collar_index_unique sep hi hk hc hc'
  exact (hl hr).trans ((mul_le_mul_of_nonneg_right (size i (hB hi)) (by positivity)).trans_eq (by ring))

/-- All lower frequencies in a monomial contribute strictly less than (2/15)·2^k
when k is the largest block. -/
theorem lower_shift_bound (A : Finset ℕ) (hs : separated A) (k : ℕ)
    (gap : ∀ i ∈ A, i+4 ≤ k) (v : ℕ → ℤ) (hv : ∀ i ∈ A, band i (v i)) :
    15*|∑ i ∈ A, v i| < 2*(2:ℤ)^k := by
  induction A using Finset.induction_on_max generalizing k with
  | empty => simp
  | insert j A hmax ih =>
    have sub : A ⊆ insert j A := Finset.subset_insert _ _
    have hj := Finset.mem_insert_self j A
    have fresh : j ∉ A := fun h => (lt_irrefl _) (hmax j h)
    have hlower := ih (separated_subset hs sub) j
      (fun i hi => hs i (sub hi) j hj (hmax i hi)) (fun i hi => hv i (sub hi))
    have hg : 16*(2:ℤ)^j ≤ (2:ℤ)^k := by
      calc
        _ = (2:ℤ)^(j+4) := by rw [pow_add]; ring
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) (gap j hj)
    rw [Finset.sum_insert fresh]
    linarith [abs_add_le (v j) (∑ i ∈ A, v i),(hv j hj).2]

/-- The order and collar bounds instantiated with the actual threshold sets,
Fourier phases and scale from the proof of Proposition 5.1. -/
theorem phase_homogeneous_bounds (μ : MeasureTheory.Measure Torus) (δ w : ℝ) (hd : 0 < δ)
    (hw : 0 < w) (A B : Finset ℕ) (hs : separated A) (hI : ∀ k ∈ A, collarSum μ k ≤ w)
    (hB : B ⊆ A) (r : ℕ) (m : ℤ) :
    let α := δ/(8*w)
    let U (k : ℕ) := modes (heavy μ δ k) (fun n => phaseWeight α (fsCoeff μ n))
    ‖(homogeneous U B (r+1)).coeff m‖ ≤ α/2*(1/8:ℝ)^r ∧
      (∀ k ∈ B, collar k m → 0 < r → ‖(homogeneous U B (r+1)).coeff m‖ ≤
        (α^2/2)*(heavy μ δ k).card*(1/8:ℝ)^(r-1)) := by
  let α := δ/(8*w)
  let S := heavy μ δ
  let c (n : ℕ) := phaseWeight α (fsCoeff μ n)
  let U (k : ℕ) := modes (S k) c
  have ha : 0 ≤ α := by dsimp [α]; positivity
  have hc (n : ℕ) : ‖c n‖ ≤ α/2 := norm_phaseWeight α ha _
  have hpos (k n : ℕ) (hn : n ∈ S k) : 0 < n :=
    lt_of_lt_of_le (pow_pos (by decide : 0 < 2) _) (Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1).1
  have size (k : ℕ) : mass (U k) ≤ α*(S k).card := by
    exact (modes_mass _ (hpos k) _ _ (by positivity) (fun n _ => hc n)).trans_eq (by ring)
  apply homogeneous_bounds U α (fun k => ((S k).card : ℝ)) ha A hs _ _
    (fun k _ => modes_peak _ (hpos k) c _ (by positivity) (fun n _ => hc n))
    (fun k _ => size k) (fun _ _ => Nat.cast_nonneg _) B hB r m
  · intro k _ n hn
    have h := Finset.mem_Ico.mp (Finset.mem_filter.mp (modes_support _ _ hn)).1
    have hu : n.natAbs < 2*2^k := by simpa [pow_succ,Nat.mul_comm] using h.2
    change (2:ℤ)^k ≤ |n| ∧ |n| < 2*2^k
    rw [← Int.natCast_natAbs]
    exact ⟨by exact_mod_cast h.1,by exact_mod_cast hu⟩
  · intro k hk
    apply (size k).trans
    have hblk : blockSum μ k ≤ collarSum μ k := (le_max_left ..).trans (le_max_right ..)
    have hb := (heavy_cost μ δ k).trans (hblk.trans (hI k hk))
    dsimp only [α]; rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ (by positivity : 0 < 8*w)).mpr (by change δ*((S k).card:ℝ) ≤ w at hb; linarith)

end Holland.Estimates
