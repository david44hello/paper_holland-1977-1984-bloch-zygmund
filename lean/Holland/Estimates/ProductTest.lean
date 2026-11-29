-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Holland.Estimates.Collars
import Mathlib.Tactic

/-! # Integration of the strictly positive trigonometric product in Proposition 5.1 -/

@[expose] public noncomputable section
namespace Holland.Estimates
open MeasureTheory

def expect (μ : Measure Torus) (p : Poly) : ℝ := (∫ x, evaluate x p ∂μ).re

theorem expect_add (μ : Measure Torus) [IsFiniteMeasure μ] (p q : Poly) :
    expect μ (p+q) = expect μ p + expect μ q := by
  simp only [expect,map_add,integral_add (integrable_evaluate μ p) (integrable_evaluate μ q),
    Complex.add_re]

theorem expect_sub (μ : Measure Torus) [IsFiniteMeasure μ] (p q : Poly) :
    expect μ (p-q) = expect μ p - expect μ q := by
  simp only [expect,map_sub,integral_sub (integrable_evaluate μ p) (integrable_evaluate μ q),
    Complex.sub_re]

theorem expect_le_coeff (μ : Measure Torus) [IsFiniteMeasure μ] (p : Poly) (c : ℝ)
    (hc : ∀ n, ‖p.coeff n‖ ≤ c) :
    expect μ p ≤ c * ∑ n ∈ p.coeff.support, ‖fsCoeff μ (-n)‖ := by
  unfold expect
  rw [integral_evaluate,Finset.mul_sum]
  refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
  apply Finset.sum_le_sum
  intro n _
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hc n) (norm_nonneg _)

theorem expect_real (μ : Measure Torus) [IsFiniteMeasure μ] (p : Poly) :
    expect μ p = ∫ x, (evaluate x p).re ∂μ :=
  (integral_re (integrable_evaluate μ p)).symm

theorem expect_defect_lt_one (μ : Measure Torus) [IsProbabilityMeasure μ]
    (U : ℕ → Poly) (I : Finset ℕ) (v : ℕ → Torus → ℝ)
    (hv : ∀ k ∈ I, ∀ x, evaluate x (U k) = (v k x : ℂ))
    (small : ∀ k ∈ I, ∀ x, v k x ≤ 1/8) :
    expect μ (defect U I) < 1 := by
  let R := ∏ k ∈ I, (1 - U k)
  have point (x : Torus) : evaluate x R = ((∏ k ∈ I, (1 - v k x) : ℝ) : ℂ) := by
    simp only [R,map_prod,map_sub,map_one,Complex.ofReal_prod]
    apply Finset.prod_congr rfl
    intro k hk
    rw [hv k hk x]
    norm_cast
  have hbound (x : Torus) : (7/8:ℝ)^I.card ≤ (evaluate x R).re := by
    rw [point,Complex.ofReal_re,← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => by norm_num)
      (fun k hk => by linarith [small k hk x])
  have hr : (7/8:ℝ)^I.card ≤ expect μ R := by
    rw [expect_real]
    calc
      _ = ∫ _ : Torus, (7/8:ℝ)^I.card ∂μ := by simp
      _ ≤ _ := integral_mono (integrable_const _) (integrable_evaluate μ R).re hbound
  change expect μ (1-R) < 1
  rw [expect_sub]
  have h1 : expect μ (1 : Poly) = 1 := by simp [expect]
  have hpos : 0 < (7/8:ℝ)^I.card := by positivity
  linarith

/-- Sum the test polynomial by its greatest block. At stage k the Fourier
support of the error is entirely in k's collar. -/
theorem defect_lower (μ : Measure Torus) [IsProbabilityMeasure μ]
    (U : ℕ → Poly) (N : ℕ → ℝ) (α δ w : ℝ) (ha : 0 ≤ α) (hw : 0 ≤ w)
    (I : Finset ℕ) (sep : separated I)
    (banded : ∀ k ∈ I, ∀ m ∈ (U k).coeff.support, band k m)
    (small : ∀ k ∈ I, mass (U k) ≤ 1/8)
    (peak : ∀ k ∈ I, ∀ m, ‖(U k).coeff m‖ ≤ α/2)
    (size : ∀ k ∈ I, mass (U k) ≤ α*N k)
    (hn : ∀ k ∈ I, 0 ≤ N k)
    (test : ∀ k ∈ I, α*δ*N k ≤ expect μ (U k))
    (budget : ∀ k ∈ I, ∀ s : Finset ℤ, (∀ m ∈ s, collar k m) →
      ∑ m ∈ s, ‖fsCoeff μ (-m)‖ ≤ 6*w) :
    (α*δ - (4*α/7)*α*(6*w))*(∑ k ∈ I, N k) ≤ expect μ (defect U I) := by
  classical
  induction I using Finset.induction_on_max with
  | empty => simp [defect,expect]
  | insert k s hmax ih =>
    have sub : s ⊆ insert k s := Finset.subset_insert _ _
    have hk := Finset.mem_insert_self k s
    have fresh : k ∉ s := fun h => (lt_irrefl k) (hmax k h)
    have hs := separated_subset sep sub
    have old := ih hs (fun j hj => banded j (sub hj)) (fun j hj => small j (sub hj))
      (fun j hj => peak j (sub hj)) (fun j hj => size j (sub hj)) (fun j hj => hn j (sub hj))
      (fun j hj => test j (sub hj)) (fun j hj => budget j (sub hj))
    obtain ⟨support,uniform⟩ := defect_bounds U α ha s hs (fun j hj => banded j (sub hj))
      (fun j hj => small j (sub hj)) (fun j hj => peak j (sub hj))
    let E := U k * defect U s
    have supE : ∀ m ∈ E.coeff.support, collar k m := fun m hm =>
      shifted_support _ _ k s (fun j hj => sep j (sub hj) k hk (hmax j hj))
        (banded k hk) support (Finsupp.mem_support_iff.mp hm)
    have normE (m : ℤ) : ‖E.coeff m‖ ≤ α*N k*(4*α/7) :=
      (coeff_mul_bound _ _ m _ uniform).trans (mul_le_mul_of_nonneg_right (size k hk) (by positivity))
    have cost := expect_le_coeff μ E _ normE
    have cost' := mul_le_mul_of_nonneg_left (budget k hk _ supE)
      (show 0 ≤ α*N k*(4*α/7) by have := hn k hk; positivity)
    rw [Finset.sum_insert fresh,defect_insert U fresh,expect_sub,expect_add]
    change _ ≤ expect μ (defect U s) + expect μ (U k) - expect μ E
    nlinarith only [old,test k hk,cost,cost']

theorem residue_count (μ : Measure Torus) [IsProbabilityMeasure μ] (U : ℕ → Poly)
    (N : ℕ → ℝ) (δ w : ℝ) (hd : 0 < δ) (hw : 0 < w) (I : Finset ℕ)
    (lower : let α := δ/(8*w); (α*δ - (4*α/7)*α*(6*w))*(∑ k ∈ I, N k) ≤ expect μ (defect U I))
    (upper : expect μ (defect U I) < 1) :
    ∑ k ∈ I, N k < 14*w/δ^2 := by
  have coef : δ/(8*w)*δ - (4*(δ/(8*w))/7)*(δ/(8*w))*(6*w) = δ^2/(14*w) := by
    field_simp [hw.ne']; ring
  dsimp only at lower
  rw [coef] at lower
  apply (lt_div_iff₀ (sq_pos_of_pos hd)).mpr
  have h' : δ^2 * (∑ k ∈ I, N k) / (14*w) < 1 := by
    exact (by simpa only [div_mul_eq_mul_div] using lower.trans_lt upper)
  have h'' := (div_lt_iff₀ (show 0 < 14*w by positivity)).mp h'
  linarith

end Holland.Estimates
