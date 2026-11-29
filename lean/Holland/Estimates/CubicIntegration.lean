-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Holland.Estimates.CubicMoment
public import Holland.Estimates.IntegratedCircle
import Mathlib.Tactic

/-! # The weighted cubic coefficient integral of Theorem 1.2(iii) -/

@[expose] public noncomputable section
namespace Holland.Estimates
open MeasureTheory Set

def cubicRadial (M p : ℝ) (n : ℕ) (r : ℝ) :=
  radialCoefficientDensity n 3 r / (radiusLog M (Real.sqrt r))^p

def weightedGreen (F : ℂ → ℂ) (M p r : ℝ) :=
  diskEnergyDensity F 1 r / (radiusLog M (Real.sqrt r))^p

private theorem sq_deriv (r : ℝ) : HasDerivAt (fun x : ℝ => x^2) (2*r) r := by
  simpa using hasDerivAt_pow 2 r

theorem cubic_change {M p : ℝ} (hM : 0 ≤ M) (hp : 0 ≤ p) (n : ℕ) :
    IntervalIntegrable (cubicRadial M p n) volume 0 1 ∧
    ((n:ℝ)+1)^3 * (∫ r in (0:ℝ)..1, cubicRadial M p n r) = cubicMoment M p ((n:ℝ)+1) := by
  let g := cubicDensity M p ((n:ℝ)+1)
  let H (r : ℝ) := g (r^2)*(2*r)
  have posder (r : ℝ) (hr : r ∈ Ioo (min (0:ℝ) 1) (max (0:ℝ) 1)) : 0 ≤ 2*r := by
    have := hr.1
    simp at this
    positivity
  have hg : IntervalIntegrable g volume 0 1 := cubicDensity_integrable hM hp (by
    linarith [Nat.cast_nonneg (α := ℝ) n])
  have hint : IntervalIntegrable H volume 0 1 := by
    apply (intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonneg
      (g := g) (continuous_id.pow 2).continuousOn (fun r _ => sq_deriv r) posder).mpr
    simpa using hg
  have eq (r : ℝ) (hr : r ∈ Icc 0 1) : H r = 4*cubicRadial M p n r := by
    dsimp only [H,g,cubicDensity,cubicRadial]
    rw [Real.sqrt_sq hr.1,div_mul_eq_mul_div,radialDensity_square n 3 r hr]
    ring
  have hi : IntervalIntegrable (cubicRadial M p n) volume 0 1 := by
    apply (hint.div_const 4).congr
    intro r hr
    rw [uIoc_of_le zero_le_one] at hr
    change H r / 4 = cubicRadial M p n r
    rw [eq r ⟨hr.1.le,hr.2⟩]
    ring
  refine ⟨hi,?_⟩
  have changeVar := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (g := g)
    (continuous_id.pow 2).continuousOn (fun r _ => sq_deriv r) posder
  change (∫ r in (0:ℝ)..1, H r) = ∫ t in (0:ℝ)^2..1^2, g t at changeVar
  rw [intervalIntegral.integral_congr (fun r hr => eq r (by simpa [uIcc_of_le zero_le_one] using hr)),
    intervalIntegral.integral_const_mul] at changeVar
  simp only [zero_pow (by decide : (2:ℕ) ≠ 0),one_pow] at changeVar
  change _ = ((n:ℝ)+1)^3/4*(∫ t in (0:ℝ)..1,g t)
  rw [← changeVar]; ring

theorem cubic_weighted_sum {F : ℂ → ℂ} {a : ℕ → ℂ} (hF : Bloch F)
    (ht : HasTaylorCoefficients F a) (hpos : ∀ z ∈ disc, 0 < (F z).re) (h0 : (F 0).re=1)
    {p C : ℝ} (hp : 0 ≤ p) (hM : 0 ≤ blochSemi F)
    (hi : IntervalIntegrable (weightedGreen F (blochSemi F) p) volume 0 1)
    (hC : (∫ r in (0:ℝ)..1,weightedGreen F (blochSemi F) p r) ≤ C) (s : Finset ℕ) :
    ∑ n ∈ s, ‖a (n+1)‖^3*cubicMoment (blochSemi F) p ((n:ℝ)+1) ≤ blochSemi F*C := by
  let M := blochSemi F
  let c (n : ℕ) := ((n:ℝ)+1)^3*‖a (n+1)‖^3
  let g (n : ℕ) (r : ℝ) := c n*cubicRadial M p n r
  have gI (n : ℕ) : IntervalIntegrable (g n) volume 0 1 :=
    (cubic_change hM hp n).1.const_mul (c n)
  have sumI : IntervalIntegrable (fun r => ∑ n ∈ s, g n r) volume 0 1 := by
    have he : (fun r => ∑ n ∈ s,g n r) = ∑ n ∈ s, g n := by funext r; simp [Finset.sum_apply]
    rw [he]
    exact IntervalIntegrable.sum s fun n _ => gI n
  have eq (n : ℕ) : ‖a (n+1)‖^3*cubicMoment M p ((n:ℝ)+1) = ∫ r in (0:ℝ)..1, g n r := by
    rw [← (cubic_change hM hp n).2]
    dsimp only [g]
    rw [intervalIntegral.integral_const_mul]
    dsimp [c]; ring
  change (∑ n ∈ s, ‖a (n+1)‖^3*cubicMoment M p ((n:ℝ)+1)) ≤ M*C
  simp_rw [eq]
  rw [← intervalIntegral.integral_finsetSum (fun n _ => gI n)]
  calc
    _ ≤ ∫ r in (0:ℝ)..1, M*weightedGreen F M p r := by
      apply intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one sumI (hi.const_mul M)
      intro r hr
      have hpoint := radial_energy_point hF ht hpos h0 (by norm_num : (3:ℝ) ≤ 3) s hr
      norm_num at hpoint
      let L := radiusLog M (Real.sqrt r)
      have hL := one_le_radiusLog hM ⟨Real.sqrt_nonneg r,Real.sqrt_le_one.mpr hr.2.le⟩
      have hdiv := div_le_div_of_nonneg_right hpoint (Real.rpow_nonneg (zero_le_one.trans hL) p)
      rw [Finset.sum_div] at hdiv
      convert hdiv using 1
      · apply Finset.sum_congr rfl
        intro n _
        dsimp only [g,c,cubicRadial,M]
        ring
      · dsimp only [weightedGreen,M]
        ring
    _ = M * ∫ r in (0:ℝ)..1, weightedGreen F M p r := intervalIntegral.integral_const_mul ..
    _ ≤ M*C := mul_le_mul_of_nonneg_left hC hM

theorem cubic_from_green {F : ℂ → ℂ} {a : ℕ → ℂ} (hF : Bloch F) (ht : HasTaylorCoefficients F a)
    (hpos : ∀ z ∈ disc, 0 < (F z).re) (h0 : (F 0).re=1) {ε : ℝ} (hε : 0 < ε)
    (hM : 0 ≤ blochSemi F)
    (hi : IntervalIntegrable (weightedGreen F (blochSemi F) (1+ε)) volume 0 1)
    (hE : (∫ r in (0:ℝ)..1,weightedGreen F (blochSemi F) (1+ε) r) ≤ 2*(1+ε)/ε) :
    let term (n : ℕ) := ‖a (n+1)‖^3/(frequencyLog (blochSemi F) ((n:ℝ)+1))^(1+ε)
    Summable term ∧ (∑' n, term n) ≤ 64*Real.exp (3/2)*(1+ε)/ε * blochSemi F := by
  let p := 1+ε
  let M := blochSemi F
  let term (n : ℕ) := ‖a (n+1)‖^3/(frequencyLog M ((n:ℝ)+1))^p
  let c := Real.exp (-(3/2:ℝ))/32
  have hc : 0 < c := by dsimp [c]; positivity
  have hD (n : ℕ) : 0 < (frequencyLog M ((n:ℝ)+1))^p := Real.rpow_pos_of_pos
    (zero_lt_one.trans_le (one_le_frequencyLog hM (by linarith [Nat.cast_nonneg (α := ℝ) n]))) _
  have ht0 (n : ℕ) : 0 ≤ term n := div_nonneg (by positivity) (hD n).le
  have each (n : ℕ) : term n*c ≤ ‖a (n+1)‖^3*cubicMoment M p ((n:ℝ)+1) := by
    have hl := (cubicMoment_gt hM (by dsimp [p]; linarith : 0 ≤ p)
      (by linarith [Nat.cast_nonneg (α := ℝ) n] : 1 ≤ (n:ℝ)+1)).le
    exact (show term n*c = ‖a (n+1)‖^3*(Real.exp (-(3/2:ℝ))/(32*(frequencyLog M ((n:ℝ)+1))^p)) by
      dsimp only [term,c]; ring).le.trans (mul_le_mul_of_nonneg_left hl (by positivity))
  have finite (s : Finset ℕ) : (∑ n ∈ s,term n) ≤ M*(2*(1+ε)/ε)/c := by
    apply (le_div_iff₀ hc).mpr
    rw [Finset.sum_mul]
    exact (Finset.sum_le_sum fun n _ => each n).trans (cubic_weighted_sum hF ht hpos h0
      (by dsimp [p]; linarith : 0 ≤ p) hM hi hE s)
  refine ⟨summable_of_sum_le ht0 finite,(Real.tsum_le_of_sum_le ht0 finite).trans_eq ?_⟩
  dsimp only [c,M]
  rw [Real.exp_neg]
  field_simp <;> ring

end Holland.Estimates
