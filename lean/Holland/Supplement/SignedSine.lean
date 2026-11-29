-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Holland.Counterexample.SignedZygmund
public import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Tactic

/-! # Absolute and uniform convergence of the signed primitive's sine series -/

@[expose] public noncomputable section

namespace Holland.Supplement.SignedSine

open Holland.Counterexample Holland.Counterexample.SignedDyadic MeasureTheory Filter Set
open scoped Topology Real ComplexConjugate

def majorant (s : Signed) (n : ℕ) := ‖coeff s n‖ / (n : ℝ)

theorem majorant_sum (s : Signed) {B : ℝ} (hb : ∀ k, blocks s k ≤ B) :
    Summable (majorant s) ∧ ∑' n, majorant s n ≤ 2*B := by
  have hs := summable_geometric_two.mul_left B
  have hrow (k : ℕ) : ∑ n ∈ dyadicBlock k, majorant s n ≤ B*(1/2:ℝ)^k := by
    calc
      _ ≤ (1/2:ℝ)^k * ∑ n ∈ dyadicBlock k, ‖coeff s n‖ := by
        apply compare_block
        intro n hn
        have h : (2:ℝ)^k ≤ n := by exact_mod_cast (Finset.mem_Ico.mp hn).1
        have hp : (0:ℝ) < 2^k := by positivity
        rw [majorant, one_div, inv_pow, div_eq_mul_inv, mul_comm _ ‖coeff s n‖]
        exact mul_le_mul_of_nonneg_left (inv_anti₀ hp h) (norm_nonneg _)
      _ ≤ _ := by rw [mul_comm B]; exact mul_le_mul_of_nonneg_left (hb k) (by positivity)
  obtain ⟨hs',h⟩ := sum_from_block_bounds (f := majorant s) (fun n => by unfold majorant; positivity)
    (by simp [majorant]) hs hrow
  rw [tsum_mul_left,tsum_geometric_two] at h
  exact ⟨hs',by linarith⟩

def primitiveMap (s : Signed) (hs : Atomless s) : C(Torus,ℂ) :=
  ⟨fun x => (W s x : ℂ), Complex.continuous_ofReal.comp (continuous_W s hs)⟩

theorem fourier_summable (s : Signed) {B : ℝ} (hb : ∀ k, blocks s k ≤ B) :
    Summable (fun n : ℤ => ‖fourierCoeff (fun x => (W s x : ℂ)) n‖) := by
  let C := fourierCoeff (fun x => (W s x : ℂ))
  have hs := atomless_of_block_bound s hb
  have hpos (n : ℕ) (hn : n ≠ 0) : ‖C n‖ = majorant s n / (2*π) := by
    change ‖fourierCoeff (fun x => (W s x : ℂ)) (n : ℤ)‖ = _
    rw [fourierCoeff_W s hs (by exact_mod_cast hn)]
    simp only [norm_div, norm_mul, Complex.norm_I, Int.cast_natCast, Complex.norm_natCast, Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos Real.pi_pos, Complex.norm_ofNat, mul_one, majorant]
    ring
  have hpp : Summable (fun j : ℕ => ‖C ((j:ℤ)+1)‖) := by
    apply (((summable_nat_add_iff 1).2 (majorant_sum s hb).1).div_const (2*π)).congr
    intro j
    simpa only [Nat.cast_add_one] using (hpos (j+1) (Nat.succ_ne_zero _)).symm
  apply Summable.of_add_one_of_neg_add_one hpp
  apply hpp.congr
  intro j
  have hn : (j:ℤ)+1 ≠ 0 := by omega
  dsimp only [C]
  simp only [fourierCoeff_W s hs hn, fourierCoeff_W s hs (neg_ne_zero.mpr hn), coeff_neg,
    norm_div, norm_mul, Complex.norm_conj, Int.cast_neg, norm_neg]

def sineTerm (s : Signed) (j : ℕ) (θ : ℝ) :=
  (coeff s ((j:ℤ)+1)).re / (π*((j:ℝ)+1)) * Real.sin (((j:ℝ)+1)*θ)

theorem char_im (n : ℤ) (θ : ℝ) : (fourier n (phase θ)).im = Real.sin ((n:ℝ)*θ) := by
  rw [phase,fourier_coe_apply,← Complex.exp_ofReal_mul_I_im]
  congr 2
  push_cast
  field_simp [Real.pi_ne_zero] <;> ring

private theorem pair_real (s : Signed) (hs : Atomless s) (hc : Nonnegative s) (j : ℕ) (θ : ℝ) :
    let C := fourierCoeff (fun x => (W s x : ℂ))
    let n := (j:ℤ)+1
    (C n * fourier n (phase θ) + C (-n) * fourier (-n) (phase θ)).re = sineTerm s j θ := by
  let n : ℤ := (j:ℤ)+1
  have hn : n ≠ 0 := by dsimp [n]; omega
  let c := (coeff s n).re
  let u := c / (2*π*(n:ℝ))
  have hp : fourierCoeff (fun x => (W s x : ℂ)) n = -(u:ℂ)*Complex.I := by
    rw [fourierCoeff_W s hs hn, ← coeff_real s hc n]
    dsimp [u,c]
    push_cast
    field_simp [Complex.I_ne_zero, Real.pi_ne_zero, hn] <;> ring_nf <;> simp [Complex.I_sq]
  have hm : fourierCoeff (fun x => (W s x : ℂ)) (-n) = (u:ℂ)*Complex.I := by
    rw [fourierCoeff_W s hs (neg_ne_zero.mpr hn), coeff_neg, ← coeff_real s hc n, Complex.conj_ofReal]
    dsimp [u,c]
    push_cast
    field_simp [Complex.I_ne_zero, Real.pi_ne_zero, hn] <;> ring_nf <;> simp [Complex.I_sq]
  change (fourierCoeff (fun x => (W s x : ℂ)) n * fourier n (phase θ) +
    fourierCoeff (fun x => (W s x : ℂ)) (-n) * fourier (-n) (phase θ)).re = _
  rw [hp,hm,fourier_neg]
  simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
    Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re,Complex.I_im, char_im, zero_mul, mul_zero, zero_add, mul_one, sub_zero]
  dsimp only [u,c,n,sineTerm]
  push_cast
  field_simp [Real.pi_ne_zero,show (j:ℝ)+1 ≠ 0 by positivity] <;> ring

theorem sine_series (s : Signed) (hc : Nonnegative s) {B : ℝ} (hb : ∀ k, blocks s k ≤ B) (θ : ℝ) :
    HasSum (fun j => sineTerm s j θ)
      (radianPrimitive s θ - (fourierCoeff (fun x => (W s x : ℂ)) 0).re) := by
  have hs := atomless_of_block_bound s hb
  let F := primitiveMap s hs
  let x := phase θ
  have hp := has_pointwise_sum_fourier_series_of_summable (f := F)
    (fourier_summable s hb).of_norm x
  have ht := (hasSum_nat_add_iff' 1).2 hp.nat_add_neg
  have hr := Complex.hasSum_re ht
  simp only [Finset.sum_range_one, Nat.cast_zero, neg_zero, fourier_zero, smul_eq_mul,
    mul_one,Complex.add_re,Complex.sub_re] at hr
  convert hr.congr_fun (fun j => (pair_real s hs hc j θ).symm) using 1
  rw [primitive_eq]
  dsimp only [F,primitiveMap,x,ContinuousMap.coe_mk,Complex.ofReal_re]
  ring

theorem uniform_sine (s : Signed) (hc : Nonnegative s) {B : ℝ} (hb : ∀ k, blocks s k ≤ B) :
    TendstoUniformly (fun N θ => ∑ j ∈ Finset.range N, sineTerm s j θ)
      (fun θ => radianPrimitive s θ - (fourierCoeff (fun x => (W s x : ℂ)) 0).re) atTop := by
  have h := ((summable_nat_add_iff 1).2 (majorant_sum s hb).1).div_const π
  have hm (j : ℕ) (θ : ℝ) : ‖sineTerm s j θ‖ ≤ majorant s (j+1)/π := by
    rw [sineTerm, Real.norm_eq_abs, abs_mul, abs_of_nonneg (div_nonneg (hc _).2 (by positivity))]
    apply le_trans (mul_le_of_le_one_right (div_nonneg (hc _).2 (by positivity)) (Real.abs_sin_le_one _))
    simp only [majorant, Nat.cast_add_one, coeff_norm s hc]
    apply le_of_eq
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  have eqf : (fun θ => ∑' j, sineTerm s j θ) =
      (fun θ => radianPrimitive s θ - (fourierCoeff (fun x => (W s x : ℂ)) 0).re) :=
    funext fun θ => (sine_series s hc hb θ).tsum_eq
  rw [← eqf]
  exact tendstoUniformly_tsum_nat h hm

/-- Equation (2), with the sine-squared multiplier kept before bounding by dyadic blocks. -/
theorem second_difference (s : Signed) (hc : Nonnegative s) {B : ℝ} (hb : ∀ k, blocks s k ≤ B)
    (θ h : ℝ) : |Holland.secondDifference (radianPrimitive s) θ h| ≤
      (4/π)*∑' j : ℕ, ((coeff s ((j:ℤ)+1)).re/((j:ℝ)+1)) * Real.sin (((j:ℝ)+1)*h/2)^2 := by
  let v := fun j : ℕ => ((coeff s ((j:ℤ)+1)).re/((j:ℝ)+1)) * Real.sin (((j:ℝ)+1)*h/2)^2
  have hv : Summable v := by
    apply Summable.of_nonneg_of_le (fun j => mul_nonneg (div_nonneg (hc _).2 (by positivity)) (sq_nonneg _)) _
      ((summable_nat_add_iff 1).2 (majorant_sum s hb).1)
    intro j
    simp only [majorant,Nat.cast_add_one,coeff_norm s hc]
    exact mul_le_of_le_one_right (div_nonneg (hc _).2 (by positivity)) (Real.sin_sq_le_one _)
  let D := fun j => sineTerm s j (θ+h) + sineTerm s j (θ-h) - 2*sineTerm s j θ
  have hsum : HasSum D (Holland.secondDifference (radianPrimitive s) θ h) := by
    have hh := ((sine_series s hc hb (θ+h)).add (sine_series s hc hb (θ-h))).sub ((sine_series s hc hb θ).mul_left 2)
    convert hh using 1 <;> simp [D,Holland.secondDifference] <;> ring
  have hm (j : ℕ) : ‖D j‖ ≤ (4/π)*v j := by
    let n : ℝ := j+1
    let b := (coeff s ((j:ℤ)+1)).re/(π*n)
    have ht : D j = -4*(b*Real.sin (n*θ))*Real.sin (n*h/2)^2 := by
      change b*Real.sin (n*(θ+h)) + b*Real.sin (n*(θ-h)) - 2*(b*Real.sin (n*θ)) = _
      rw [mul_add n θ h,mul_sub n θ h,Real.sin_add,Real.sin_sub,Real.sin_sq_eq_half_sub]
      rw [show 2*(n*h/2) = n*h by ring]
      ring
    have hb' : 0 ≤ b := div_nonneg (hc _).2 (by dsimp [n]; positivity)
    rw [ht,Real.norm_eq_abs]
    simp only [abs_mul, abs_of_nonneg hb', abs_of_nonneg (sq_nonneg (Real.sin (n*h/2))),abs_neg,show |(4:ℝ)| = 4 by norm_num]
    calc
      _ ≤ 4*(b*1)*Real.sin (n*h/2)^2 := by gcongr; exact Real.abs_sin_le_one _
      _ = (4/π)*v j := by dsimp [b,n,v]; simp only [div_eq_mul_inv,mul_inv_rev]; ring
  simpa only [Real.norm_eq_abs,tsum_mul_left,v] using hsum.norm_le_of_bounded (hv.hasSum.mul_left (4/π)) hm

end Holland.Supplement.SignedSine
