-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Holland.Estimates.ProductTest
public import Holland.Estimates.CollarMass
import Mathlib.Tactic

/-! # The real trigonometric test of all heavy coefficients in a block -/

@[expose] public noncomputable section
namespace Holland.Estimates
open MeasureTheory
open scoped ComplexConjugate

def phaseWeight (α : ℝ) (z : ℂ) := (α : ℂ)/2 * (z / (‖z‖ : ℂ))

theorem norm_phaseWeight (α : ℝ) (ha : 0 ≤ α) (z : ℂ) : ‖phaseWeight α z‖ ≤ α/2 := by
  by_cases hz : z = 0
  · simp [hz,phaseWeight]
    positivity
  · simp [phaseWeight,norm_mul,norm_div,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg ha,abs_of_nonneg (norm_nonneg z),norm_ne_zero_iff.mpr hz]

theorem phase_pair (α : ℝ) (z : ℂ) :
    phaseWeight α z * conj z = ((α*‖z‖/2 : ℝ) : ℂ) := by
  by_cases hz : z=0
  · simp [hz,phaseWeight]
  · have hn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr hz)
    calc
      _ = ((α:ℂ)/2/(‖z‖:ℂ))*(z * conj z) := by unfold phaseWeight; ring
      _ = _ := by rw [Complex.mul_conj']; push_cast; field_simp

def mode (n : ℕ) (c : ℂ) : Poly :=
  AddMonoidAlgebra.single (n : ℤ) c + AddMonoidAlgebra.single (-(n : ℤ)) (conj c)

def modes (S : Finset ℕ) (c : ℕ → ℂ) : Poly := ∑ n ∈ S, mode n (c n)

theorem mode_coeff (n : ℕ) (c : ℂ) (m : ℤ) :
    (mode n c).coeff m = (if (n:ℤ) = m then c else 0) +
      (if -(n:ℤ) = m then conj c else 0) := by
  simp only [mode,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,AddMonoidAlgebra.coeff_single_apply]

theorem off_mode {n : ℕ} (c : ℂ) {m : ℤ} (hne : n ≠ m.natAbs) : (mode n c).coeff m = 0 := by
  have h₁ : (n:ℤ) ≠ m := fun he => hne (by rw [← he]; simp)
  have h₂ : -(n:ℤ) ≠ m := fun he => hne (by rw [← he]; simp)
  simp [mode_coeff,h₁,h₂]

theorem modes_coeff (S : Finset ℕ) (c : ℕ → ℂ) (m : ℤ) :
    (modes S c).coeff m = if m.natAbs ∈ S then (mode m.natAbs (c m.natAbs)).coeff m else 0 := by
  classical
  simp only [modes,AddMonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply]
  split_ifs with h
  · exact Finset.sum_eq_single_of_mem _ h fun n _ hn => off_mode _ hn
  · exact Finset.sum_eq_zero fun n hn => off_mode _ (fun he => h (he ▸ hn))

theorem modes_support (S : Finset ℕ) (c : ℕ → ℂ) {m : ℤ}
    (hm : m ∈ (modes S c).coeff.support) : m.natAbs ∈ S := by
  by_contra h
  exact Finsupp.mem_support_iff.mp hm (by simp [modes_coeff,h])

theorem modes_peak (S : Finset ℕ) (hpos : ∀ n ∈ S, 0 < n) (c : ℕ → ℂ)
    (b : ℝ) (hb : 0 ≤ b) (hc : ∀ n ∈ S, ‖c n‖ ≤ b) (m : ℤ) :
    ‖(modes S c).coeff m‖ ≤ b := by
  rw [modes_coeff]
  split_ifs with h
  · have hn := hpos _ h
    have hr := hc _ h
    rw [mode_coeff]
    have hn' : (0:ℤ) < m.natAbs := by exact_mod_cast hn
    split_ifs with hp hm hm
    · exfalso; omega
    · simpa only [add_zero] using hr
    · simpa only [zero_add,Complex.norm_conj] using hr
    · simpa using hb
  · simpa using hb

theorem modes_mass (S : Finset ℕ) (hpos : ∀ n ∈ S, 0 < n) (c : ℕ → ℂ)
    (b : ℝ) (hb : 0 ≤ b) (hc : ∀ n ∈ S, ‖c n‖ ≤ b) :
    mass (modes S c) ≤ 2*S.card*b := by
  let P := modes S c
  let plus := S.image (fun n : ℕ => (n : ℤ))
  let minus := S.image (fun n : ℕ => -(n : ℤ))
  have sub : P.coeff.support ⊆ plus ∪ minus := by
    intro m hm
    have hs := modes_support S c hm
    by_cases hm' : 0 ≤ m
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_,hs,by simp [abs_of_nonneg hm']⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,hs,by simp [abs_of_neg (lt_of_not_ge hm')]⟩)
  have hcard : P.coeff.support.card ≤ 2*S.card := by
    have h := (Finset.card_le_card sub).trans (Finset.card_union_le plus minus)
    have hp : plus.card ≤ S.card := Finset.card_image_le
    have hm : minus.card ≤ S.card := Finset.card_image_le
    omega
  calc
    _ ≤ ∑ _m ∈ P.coeff.support, b := Finset.sum_le_sum fun m _ => modes_peak S hpos c b hb hc m
    _ = (P.coeff.support.card:ℝ)*b := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hb

theorem evaluate_mode (n : ℕ) (c : ℂ) (x : Torus) :
    evaluate x (mode n c) = c * fourier n x + conj (c * fourier n x) := by
  simp only [mode,map_add,evaluate,AddMonoidAlgebra.lift_single,smul_eq_mul]
  change c * fourier (n:ℤ) x + conj c * fourier (-(n:ℤ)) x = _
  rw [fourier_neg,map_mul]

theorem evaluate_modes_real (S : Finset ℕ) (c : ℕ → ℂ) (x : Torus) :
    evaluate x (modes S c) = (((evaluate x (modes S c)).re : ℝ) : ℂ) := by
  apply Complex.ext
  · simp
  · simp only [modes,map_sum,Complex.im_sum,evaluate_mode,Complex.add_im,Complex.conj_im,
      add_neg_cancel,Finset.sum_const_zero,Complex.ofReal_im]

theorem norm_evaluate_le (P : Poly) (x : Torus) : ‖evaluate x P‖ ≤ mass P := by
  rw [evaluate_sum]
  refine (norm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro n _
  rw [norm_mul,show ‖fourier n x‖ = 1 from Circle.norm_coe _,mul_one]

private theorem integral_mode (μ : Measure Torus) [IsFiniteMeasure μ] (n : ℕ) (c : ℂ) :
    ∫ x, evaluate x (mode n c) ∂μ = c * fsCoeff μ (-n) + conj (c * fsCoeff μ (-n)) := by
  have hi : Integrable (fun x : Torus => c * fourier (n:ℤ) x) μ :=
    ((fourier (n:ℤ)).continuous.const_mul c).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp_rw [evaluate_mode]
  have hconj : Integrable (fun x : Torus => conj (c * fourier (n:ℤ) x)) μ :=
    (Complex.continuous_conj.comp ((fourier (n:ℤ)).continuous.const_mul c)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_add hi hconj,integral_conj,integral_const_mul]
  simp [fsCoeff]

theorem expect_phase_modes (μ : Measure Torus) [IsProbabilityMeasure μ]
    (α : ℝ) (S : Finset ℕ) :
    expect μ (modes S (fun n => phaseWeight α (fsCoeff μ n))) =
      ∑ n ∈ S, α*‖fsCoeff μ n‖ := by
  simp only [expect,modes,map_sum]
  rw [integral_finsetSum _ (fun n _ => integrable_evaluate μ _)]
  simp only [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [integral_mode,fsCoeff_neg,phase_pair]
  simp only [Complex.conj_ofReal,Complex.add_re,Complex.ofReal_re]
  ring

end Holland.Estimates
