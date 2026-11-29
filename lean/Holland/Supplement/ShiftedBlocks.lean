-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Holland.Estimates.CollarMass
import Mathlib.Tactic

/-! # Mass of translates of dyadic frequency blocks
The near estimate retains the three individual block sums. -/

@[expose] public noncomputable section
namespace Holland.Supplement.ShiftedBlocks

open MeasureTheory

/-- Fourier mass on the translate of the positive block by minus the shift. -/
def translated (μ : Measure Torus) (k : ℕ) (l : ℤ) : ℝ :=
  ∑ n ∈ dyadicBlock k, ‖fsCoeff μ ((n : ℤ) - l)‖

private def indices (k : ℕ) (l : ℤ) := (dyadicBlock k).image (fun n : ℕ ↦ (n : ℤ) - l)

private theorem translated_eq (μ : Measure Torus) (k : ℕ) (l : ℤ) :
    translated μ k l = ∑ j ∈ indices k l, ‖fsCoeff μ j‖ := by
  unfold translated indices
  rw [Finset.sum_image (fun _ _ _ _ h ↦ Int.ofNat_inj.mp (sub_left_inj.mp h))]

private theorem bounds {k : ℕ} {l j : ℤ} (hj : j ∈ indices k l) :
    (2:ℤ)^k-l ≤ j ∧ j < 2*2^k-l := by
  obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hj
  have hn' := Finset.mem_Ico.mp (show n ∈ Finset.Ico (2^k) (2^(k+1)) from hn)
  have a : (2:ℤ)^k ≤ n := by exact_mod_cast hn'.1
  have b : (n:ℤ) < 2^(k+1) := by exact_mod_cast hn'.2
  rw [pow_succ] at b
  omega

private def pos (s : Finset ℕ) := s.image (fun n : ℕ ↦ (n : ℤ))
private def neg (s : Finset ℕ) := s.image (fun n : ℕ ↦ -(n : ℤ))

private theorem sum_pos (μ : Measure Torus) (s : Finset ℕ) :
    ∑ j ∈ pos s, ‖fsCoeff μ j‖ = ∑ n ∈ s, ‖fsCoeff μ n‖ := by
  unfold pos
  rw [Finset.sum_image (fun _ _ _ _ h ↦ Int.ofNat_inj.mp h)]

private theorem sum_neg (μ : Measure Torus) (s : Finset ℕ) :
    ∑ j ∈ neg s, ‖fsCoeff μ j‖ = ∑ n ∈ s, ‖fsCoeff μ n‖ := by
  unfold neg
  rw [Finset.sum_image (fun _ _ _ _ h ↦ Int.ofNat_inj.mp (neg_inj.mp h))]
  simp only [Estimates.fsCoeff_neg, Complex.norm_conj]

private theorem sum_mono {ι : Type*} {s t : Finset ι} (hs : s ⊆ t) (f : ι → ℝ)
    (hf : ∀ j, 0 ≤ f j) : ∑ j ∈ s, f j ≤ ∑ j ∈ t, f j :=
  Finset.sum_le_sum_of_subset_of_nonneg hs fun j _ _ ↦ hf j

theorem near (μ : Measure Torus) (k : ℕ) {l : ℤ} (hl : |l| ≤ (2:ℤ)^k) :
    translated μ (k+1) l ≤ blockSum μ k + blockSum μ (k+1) + blockSum μ (k+2) := by
  let S := dyadicBlock k ∪ dyadicBlock (k+1)
  let T := S ∪ dyadicBlock (k+2)
  have hsub : indices (k+1) l ⊆ pos T := by
    intro j hj
    obtain ⟨a,b⟩ := bounds hj
    obtain ⟨c,e⟩ := abs_le.mp hl
    rw [pow_succ] at a b
    have hp : (0:ℤ) < 2^k := by positivity
    have hj0 : 0 ≤ j := by omega
    refine Finset.mem_image.mpr ⟨j.toNat, ?_, Int.toNat_of_nonneg hj0⟩
    have hu : (2:ℤ)^k ≤ j ∧ j < 8 * 2^k := by omega
    have h₁ : 2^k ≤ j.toNat := by exact_mod_cast hu.1.trans_eq (Int.toNat_of_nonneg hj0).symm
    have h₂ : j.toNat < 8 * 2^k := by
      exact_mod_cast (show (j.toNat:ℤ) < 8*2^k by simpa [Int.toNat_of_nonneg hj0] using hu.2)
    simp only [T,S,Finset.mem_union,dyadicBlock,Finset.mem_Ico,pow_succ]
    omega
  rw [translated_eq]
  refine (sum_mono hsub _ (fun _ ↦ norm_nonneg _)).trans ?_
  rw [sum_pos]
  exact (Estimates.sum_union_bound S (dyadicBlock (k+2)) _ (fun _ ↦ norm_nonneg _)).trans
    (add_le_add_left (Estimates.sum_union_bound (dyadicBlock k) (dyadicBlock (k+1))
      (fun n ↦ ‖fsCoeff μ n‖) (fun _ ↦ norm_nonneg _)) _)

private theorem prefix_mass (μ : Measure Torus) {M : ℝ} (hb : ∀ k, blockSum μ k ≤ M) (K : ℕ) :
    ∑ n ∈ Finset.Ico 1 (2^K : ℕ), ‖fsCoeff μ n‖ ≤ (K:ℝ)*M := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [← Finset.sum_Ico_consecutive _ (one_le_pow₀ (by decide : (1:ℕ) ≤ 2) : 1 ≤ 2^K)
      (pow_le_pow_right₀ (by decide : (1:ℕ) ≤ 2) K.le_succ),Nat.cast_succ,add_mul,one_mul]
    exact add_le_add ih (hb K)

private theorem two_blocks {m : ℕ} (hm : 0 < m) {p : ℕ} (hlo : m ≤ p) (hhi : p < 2*m) :
    p ∈ dyadicBlock (Nat.log 2 m) ∪ dyadicBlock (Nat.log 2 m + 1) := by
  have a := Nat.pow_log_le_self 2 (Nat.ne_of_gt hm)
  have b := Nat.lt_pow_succ_log_self (by decide : 1 < 2) m
  simp only [dyadicBlock,Finset.mem_union,Finset.mem_Ico,pow_succ] at *
  omega

/-- Uniform bound valid even when the translate crosses the origin. -/
theorem uniform (μ : Measure Torus) [IsProbabilityMeasure μ] {M : ℝ}
    (hb : ∀ k, blockSum μ k ≤ M) (k : ℕ) (l : ℤ) :
    translated μ k l ≤ 1 + (2*(k:ℝ)+2)*M := by
  let A : ℤ := 2^k-l
  let B : ℤ := 2*2^k-l
  have hN : 0 < (2:ℤ)^k := by positivity
  have hAB : B=A+2^k := by dsimp [A,B]; ring
  have hM := (blockSum_nonneg μ 0).trans (hb 0)
  let f (j : ℤ) := ‖fsCoeff μ j‖
  have hf (j : ℤ) : 0 ≤ f j := norm_nonneg _
  have htwo (m : ℕ) : (∑ n ∈ dyadicBlock (Nat.log 2 m) ∪ dyadicBlock (Nat.log 2 m+1),
      ‖fsCoeff μ n‖) ≤ 1+(2*(k:ℝ)+2)*M := by
    have h := (Estimates.sum_union_bound (dyadicBlock (Nat.log 2 m))
      (dyadicBlock (Nat.log 2 m+1)) _ (fun _ ↦ norm_nonneg _)).trans
      (add_le_add (hb (Nat.log 2 m)) (hb (Nat.log 2 m+1)))
    nlinarith [mul_nonneg (Nat.cast_nonneg k : (0:ℝ) ≤ k) hM]
  rw [translated_eq]
  by_cases hpos : (2:ℤ)^k ≤ A
  · let m := A.toNat
    have hm : (m:ℤ)=A := Int.toNat_of_nonneg (by omega)
    have HS : indices k l ⊆ pos (dyadicBlock (Nat.log 2 m) ∪ dyadicBlock (Nat.log 2 m+1)) := by
      intro j hj
      obtain ⟨u,v⟩ : A ≤ j ∧ j < B := bounds hj
      have hjn : (j.toNat:ℤ)=j := Int.toNat_of_nonneg (by omega)
      exact Finset.mem_image.mpr ⟨j.toNat,two_blocks (by omega : 0 < m) (by omega) (by omega),hjn⟩
    exact (sum_mono HS f hf).trans ((sum_pos μ _).le.trans (htwo m))
  by_cases hneg : B ≤ -(2:ℤ)^k+1
  · let m := (1-B).toNat
    have hm : (m:ℤ)=1-B := Int.toNat_of_nonneg (by omega)
    have HS : indices k l ⊆ neg (dyadicBlock (Nat.log 2 m) ∪ dyadicBlock (Nat.log 2 m+1)) := by
      intro j hj
      obtain ⟨u,v⟩ : A ≤ j ∧ j < B := bounds hj
      have hjn : ((-j).toNat:ℤ)= -j := Int.toNat_of_nonneg (by omega)
      exact Finset.mem_image.mpr ⟨(-j).toNat,two_blocks (by omega : 0 < m) (by omega) (by omega),by omega⟩
    exact (sum_mono HS f hf).trans ((sum_neg μ _).le.trans (htwo m))
  let T := Finset.Ico 1 (2^(k+1) : ℕ)
  have HS : indices k l ⊆ ({0} : Finset ℤ) ∪ (pos T ∪ neg T) := by
    intro j hj
    obtain ⟨u,v⟩ : A ≤ j ∧ j < B := bounds hj
    by_cases hz : j=0
    · simp [hz]
    apply Finset.mem_union_right
    have hc : ((2^(k+1) : ℕ):ℤ) = 2 * (2:ℤ)^k := by push_cast; rw [pow_succ,mul_comm]
    by_cases hp : 0 < j
    · apply Finset.mem_union_left
      exact Finset.mem_image.mpr ⟨j.toNat,Finset.mem_Ico.mpr ⟨by omega,by omega⟩,
        Int.toNat_of_nonneg hp.le⟩
    · apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨(-j).toNat,Finset.mem_Ico.mpr ⟨by omega,by omega⟩,by omega⟩
  have h := (sum_mono HS f hf).trans ((Estimates.sum_union_bound {0} (pos T ∪ neg T) f hf).trans
    (add_le_add_right (Estimates.sum_union_bound (pos T) (neg T) f hf) _))
  simp only [f,Finset.sum_singleton,fsCoeff_zero,norm_one,sum_pos,sum_neg] at h
  have HP := prefix_mass μ hb (k+1)
  change (∑ n ∈ T, ‖fsCoeff μ n‖) ≤ ((k+1:ℕ):ℝ)*M at HP
  push_cast at HP
  linarith

end Holland.Supplement.ShiftedBlocks
