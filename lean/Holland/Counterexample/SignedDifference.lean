-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Holland.Counterexample.SignedPrimitive
public import Holland.Counterexample.BlockMajorant
import all Holland.Counterexample.Primitive
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public noncomputable section
namespace Holland.Counterexample.SignedDyadic

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate

def delta (s : Signed) (h : ℝ) (x : Torus) := W s (x+phase h) + W s (x-phase h) - 2*W s x

theorem delta_phase (s : Signed) (θ h : ℝ) :
    delta s h (phase θ) = secondDifference (radianPrimitive s) θ h := by
  simp only [delta, secondDifference, primitive_eq,phase_add,phase_sub]

theorem continuous_delta (s : Signed) (hs : Atomless s) (h : ℝ) : Continuous (delta s h) :=
  (((continuous_W s hs).comp (continuous_id.add continuous_const)).add
    ((continuous_W s hs).comp (continuous_id.sub continuous_const))).sub (continuous_const.mul (continuous_W s hs))

def multiplier (v : ℝ) := 2*(1-Real.cos v)

theorem multiplier_nonneg (v : ℝ) : 0 ≤ multiplier v := mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.cos_le_one _))

theorem multiplier_le (v : ℝ) : multiplier v ≤ min 4 (v^2) := by
  have he : multiplier v = 4*Real.sin (v/2)^2 := by
    rw [multiplier,Real.sin_sq_eq_half_sub,show 2*(v/2) = v by ring]; ring
  rw [he]
  apply le_min <;> nlinarith [Real.sin_sq_le_one (v/2),Real.sin_sq_le_sq (x := v/2)]

def dc (s : Signed) (h : ℝ) (n : ℤ) := fourierCoeff (fun x => (delta s h x : ℂ)) n

private theorem multiplier_char (n : ℤ) (h : ℝ) :
    fourier n (phase h) + fourier n (-phase h) - 2 = -(multiplier ((n:ℝ)*h) : ℝ) := by
  rw [char_neg_arg,fourier_neg,Complex.add_conj]
  have he : (fourier n (phase h)).re = Real.cos ((n:ℝ)*h) := by
    rw [phase,fourier_re_coe]; congr 1; field_simp
  rw [he,multiplier]
  push_cast
  ring

theorem dc_eq (s : Signed) (hs : Atomless s) (h : ℝ) (n : ℤ) :
    dc s h n = -(multiplier ((n:ℝ)*h) : ℂ) * (coeff s n / (2*π*Complex.I*n)) := by
  let w (x : Torus) : ℂ := W s x
  let f (a x : Torus) := fourier (-n) x * w (x+a)
  have hi (a : Torus) : Integrable (f a) m :=
    ((fourier (-n)).continuous.mul ((Complex.continuous_ofReal.comp (continuous_W s hs)).comp
      (continuous_id.add continuous_const))).integrable_of_hasCompactSupport (.of_compactSpace _)
  have ht (a : Torus) : (∫ x, f a x ∂m) = fourier n a * fourierCoeff w n := by
    change fourierCoeff (fun x => w (x+a)) n = _
    exact fourierCoeff_translate w a n
  have hw (x : Torus) : fourier (-n) x * (delta s h x : ℂ) =
      f (phase h) x + f (-phase h) x - 2*f 0 x := by
    simp only [f,w,delta,sub_eq_add_neg,add_zero,Complex.ofReal_add,Complex.ofReal_neg,Complex.ofReal_mul,Complex.ofReal_ofNat]
    ring
  change (∫ x, fourier (-n) x * (delta s h x : ℂ) ∂m) = _
  simp_rw [hw]
  have hadd : Integrable (fun x => f (phase h) x + f (-phase h) x) m :=
    (hi (phase h)).add (hi (-phase h))
  have htwice : Integrable (fun x => (2:ℂ)*f 0 x) m := (hi 0).const_mul 2
  rw [integral_sub hadd htwice,integral_add (hi (phase h)) (hi (-phase h)),
    integral_const_mul,ht (phase h),ht (-phase h),ht 0,fourier_eval_zero,one_mul]
  rw [show fourier n (phase h)*fourierCoeff w n + fourier n (-phase h)*fourierCoeff w n -
      2*fourierCoeff w n = (fourier n (phase h)+fourier n (-phase h)-2)*fourierCoeff w n by ring,
    multiplier_char]
  by_cases hn : n = 0
  · subst n; simp [multiplier]
  · rw [show fourierCoeff w n = _ from fourierCoeff_W s hs hn] <;> push_cast <;> ring

def weight (s : Signed) (h : ℝ) (n : ℕ) : ℝ :=
  multiplier ((n:ℝ)*h) * (coeff s n).re / (2*π*n)

theorem weight_nonneg (s : Signed) (hc : Nonnegative s) (h : ℝ) (n : ℕ) : 0 ≤ weight s h n :=
  div_nonneg (mul_nonneg (multiplier_nonneg _) (hc n).2) (by positivity)

theorem coeff_real (s : Signed) (hc : Nonnegative s) (n : ℤ) : ((coeff s n).re : ℂ) = coeff s n := by
  apply Complex.ext <;> simp [(hc n).1]

theorem coeff_norm (s : Signed) (hc : Nonnegative s) (n : ℤ) : ‖coeff s n‖ = (coeff s n).re := by
  calc
    _ = ‖((coeff s n).re : ℂ)‖ := congrArg norm (coeff_real s hc n).symm
    _ = _ := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hc n).2]

theorem dc_nat (s : Signed) (hs : Atomless s) (hc : Nonnegative s) (h : ℝ) (n : ℕ) :
    dc s h n = Complex.I * (weight s h n : ℂ) := by
  rw [dc_eq s hs,weight]
  push_cast
  by_cases hn : n = 0
  · subst n; simp
  · rw [← coeff_real s hc (n:ℤ)]
    simp only [Complex.ofReal_re]
    field_simp [Complex.I_ne_zero, show (π:ℂ) ≠ 0 by exact_mod_cast Real.pi_ne_zero,
      show (n:ℂ) ≠ 0 by exact_mod_cast hn]
    ring_nf
    <;> simp [Complex.I_sq]

theorem norm_dc_nat (s : Signed) (hs : Atomless s) (hc : Nonnegative s) (h : ℝ) (n : ℕ) :
    ‖dc s h n‖ = weight s h n := by
  rw [dc_nat s hs hc,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (weight_nonneg s hc h n)]

theorem norm_dc_neg (s : Signed) (hs : Atomless s) (h : ℝ) (n : ℤ) :
    ‖dc s h (-n)‖ = ‖dc s h n‖ := by
  simp only [dc_eq s hs,coeff_neg,Int.cast_neg,neg_mul,Real.cos_neg,multiplier,norm_mul,
    norm_div,norm_neg,Complex.norm_conj,Complex.norm_intCast,abs_neg]

private theorem weight_block (s : Signed) (hc : Nonnegative s) {h : ℝ} (hh : 0 < h)
    {k n : ℕ} (hn : n ∈ dyadicBlock k) :
    weight s h n ≤ ((3/(2*π))*h*dyadicKernel (3*h/4) k)*‖coeff s n‖ := by
  obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hn
  have hlo : (2:ℝ)^k ≤ n := by exact_mod_cast hl
  have hhi : (n:ℝ) ≤ 2*2^k := by
    rw [pow_succ] at hu
    exact_mod_cast (show n ≤ 2*2^k by omega)
  have hp : (0:ℝ) < 2^k := by positivity
  have hnp := hp.trans_le hlo
  have hf : multiplier ((n:ℝ)*h)/n ≤ 3*h*dyadicKernel (3*h/4) k := by
    unfold dyadicKernel
    rw [mul_min_of_nonneg _ _ (by positivity : 0 ≤ 3*h)]
    apply le_min
    · rw [div_le_iff₀ hnp]
      refine ((multiplier_le _).trans (min_le_right _ _)).trans ?_
      nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr hhi) hnp.le) (sq_nonneg h),
        mul_nonneg (mul_nonneg hp.le hnp.le) (sq_nonneg h)]
    · rw [← div_eq_mul_inv, div_le_div_iff₀ hnp (by positivity)]
      have hmul := mul_le_mul_of_nonneg_right ((multiplier_le ((n:ℝ)*h)).trans (min_le_left _ _))
        (show 0 ≤ (2:ℝ)^k*(3*h/4) by positivity)
      nlinarith [mul_nonneg (sub_nonneg.mpr hlo) hh.le]
  rw [coeff_norm s hc,weight]
  calc
    _ = (multiplier ((n:ℝ)*h)/n) * ((coeff s n).re / (2*π)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right hf (div_nonneg (hc n).2 (by positivity))).trans_eq (by ring)

theorem delta_bound (s : Signed) {B : ℝ} (hb : ∀ k, blocks s k ≤ B)
    (hc : Nonnegative s) (h : ℝ) (hh : 0 < h) (x : Torus) :
    |delta s h x| ≤ (3/π)*h*(∑' k, blocks s k * dyadicKernel (3*h/4) k) := by
  have hs := atomless_of_block_bound s hb
  let A : ℝ := (3/(2*π))*h
  let b (k : ℕ) := blocks s k * dyadicKernel (3*h/4) k
  have hb' : Summable b := weightedKernel_summable (by positivity) (blocks_nonneg s) hb
  have hrow (k : ℕ) : ∑ n ∈ dyadicBlock k, weight s h n ≤ A*b k := by
    calc
      _ ≤ (A*dyadicKernel (3*h/4) k) * ∑ n ∈ dyadicBlock k, ‖coeff s n‖ :=
        compare_block (fun n hn => weight_block s hc hh hn)
      _ = _ := by unfold b blocks; ring
  have hzero : weight s h 0 = 0 := by simp [weight]
  obtain ⟨hpos,hbound⟩ := sum_from_block_bounds (weight_nonneg s hc h) hzero (hb'.mul_left A) hrow
  have hplus : HasSum (fun n : ℕ => ‖dc s h (n:ℤ)‖) (∑' n, weight s h n) := by
    simpa only [norm_dc_nat s hs hc] using hpos.hasSum
  have hskip := hpos.sum_add_tsum_nat_add 1
  simp only [Finset.sum_range_one,hzero,zero_add] at hskip
  have hminus : HasSum (fun n : ℕ => ‖dc s h (-((n:ℤ)+1))‖) (∑' n, weight s h n) := by
    have hshift := ((summable_nat_add_iff 1).mpr hpos).hasSum
    rw [← hskip]
    simpa only [norm_dc_neg s hs, ← Nat.cast_add_one, norm_dc_nat s hs hc] using hshift
  have hall := HasSum.of_nat_of_neg_add_one (f := fun n => ‖dc s h n‖) hplus hminus
  let F : C(Torus,ℂ) := ⟨_,Complex.continuous_ofReal.comp (continuous_delta s hs h)⟩
  have point := has_pointwise_sum_fourier_series_of_summable (f := F) hall.summable.of_norm x
  have hv := point.norm_le_of_bounded hall (fun i => by
    change ‖dc s h i * fourier i x‖ ≤ ‖dc s h i‖
    rw [norm_mul,fourier_apply,Circle.norm_coe,mul_one])
  change ‖(delta s h x : ℂ)‖ ≤ _ at hv
  rw [Complex.norm_real,Real.norm_eq_abs] at hv
  rw [tsum_mul_left] at hbound
  change |delta s h x| ≤ (3/π)*h*∑' k,b k
  apply (hv.trans (add_le_add hbound hbound)).trans_eq
  dsimp only [A]
  field_simp [Real.pi_ne_zero] <;> ring

end Holland.Counterexample.SignedDyadic
