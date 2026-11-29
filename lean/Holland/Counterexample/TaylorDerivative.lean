-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Holland.Counterexample.Herglotz
public import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic

/-! # Termwise differentiation inside the disk and a dyadic derivative bound -/

@[expose] public noncomputable section

namespace Holland.Counterexample

open Filter Set
open scoped Topology

theorem taylor_hasDerivAt {F : ℂ → ℂ} {a : ℕ → ℂ} (hF : HasTaylorCoefficients F a)
    {B : ℝ} (hB : ∀ n, ‖a n‖ ≤ B) {z : ℂ} (hz : z ∈ disc) :
    HasDerivAt F (∑' n : ℕ, a n * ((n:ℂ)*z^(n-1))) z := by
  have hz1 : ‖z‖ < 1 := by simpa [disc, Metric.mem_ball, dist_zero_right] using hz
  let ρ := (‖z‖ + 1) / 2
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hzρ : ‖z‖ < ρ := by dsimp [ρ]; linarith
  have hρ1 : ρ < 1 := by dsimp [ρ]; linarith
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  let u := fun n : ℕ => B * ((n:ℝ)*ρ^(n-1))
  have hu : Summable u := by
    have hs := (summable_pow_mul_geometric_of_norm_lt_one 1
      (show ‖ρ‖ < 1 by rwa [Real.norm_eq_abs, abs_of_pos hρ])).mul_left (B/ρ)
    refine hs.congr (fun n => ?_)
    cases n with
    | zero => simp [u]
    | succ n => simp only [pow_one, Nat.succ_sub_one, pow_succ, u]; field_simp
  have hdom (n : ℕ) (y : ℂ) (hy : y ∈ Metric.ball (0:ℂ) ρ) :
      ‖a n * ((n:ℂ)*y^(n-1))‖ ≤ u n := by
    have hyρ : ‖y‖ < ρ := by simpa using hy
    simp only [u, norm_mul, norm_pow, Complex.norm_natCast]
    gcongr
    · exact hB n
  have hzB : z ∈ Metric.ball (0:ℂ) ρ := by simpa using hzρ
  have ht := hasDerivAt_tsum_of_isPreconnected (g := fun n (x:ℂ) => a n * x^n)
    (g' := fun n (x:ℂ) => a n * ((n:ℂ)*x^(n-1))) hu Metric.isOpen_ball
    (convex_ball (0:ℂ) ρ).isPreconnected
    (fun n y _ => (hasDerivAt_pow n y).const_mul (a n)) hdom hzB (hF z hz).summable hzB
  apply ht.congr_of_eventuallyEq
  filter_upwards [Metric.isOpen_ball.mem_nhds hzB] with y hy
  exact (hF y (Metric.ball_subset_ball hρ1.le hy)).tsum_eq.symm

/-- A single term of the binomial expansion of ((1-r)+r)^(n+1). -/
theorem binomial_derivative_bound {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) {n : ℕ} (hn : 1 ≤ n) :
    ((n:ℝ)+1)*n * (1-r)^2 * r^(n-1) ≤ 2 := by
  have hterm := Finset.single_le_sum (s := Finset.range (n+1+1))
    (f := fun j => (1-r)^j*r^(n+1-j)*((n+1).choose j : ℝ))
    (fun j _ => by positivity [sub_nonneg.mpr hr1]) (Finset.mem_range.mpr (show 2 < n+1+1 by omega))
  rw [← add_pow, show (1-r)+r=1 by ring, one_pow, Nat.cast_choose_two,
    Nat.cast_add_one, add_sub_cancel_right, show n+1-2=n-1 by omega] at hterm
  linarith

theorem radial_weight_le_min {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) {n k : ℕ}
    (hn : n ∈ dyadicBlock k) :
    (1-r^2)*n*r^(n-1) ≤ 4 * min ((2:ℝ)^k*(1-r)) (((2:ℝ)^k*(1-r))⁻¹) := by
  have ⟨hlo,hhi⟩ := Finset.mem_Ico.mp hn
  have hlo' : (2:ℝ)^k ≤ n := by exact_mod_cast hlo
  have hhi' : (n:ℝ) < 2*(2:ℝ)^k := by
    rw [pow_succ] at hhi; exact_mod_cast (by omega : n < 2*2^k)
  have hn1 : 1 ≤ n := (show 0 < (2:ℕ)^k by positivity).trans_le hlo
  have hn' : 0 ≤ (n:ℝ) := by positivity
  have hp : 0 ≤ r^(n-1) := pow_nonneg hr _
  have hrf : r^(n-1) ≤ 1 := pow_le_one₀ hr hr1.le
  have ht : 0 ≤ 1-r := by linarith
  have hfac : 1-r^2 ≤ 2*(1-r) := by nlinarith [sq_nonneg (1-r)]
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 4)]
  apply le_min
  · calc
      _ ≤ (2*(1-r))*n*r^(n-1) := by gcongr
      _ ≤ (2*(1-r))*(2*2^k)*1 := by gcongr
      _ = _ := by ring
  · rw [← div_eq_mul_inv, le_div_iff₀ (by positivity : 0 < (2:ℝ)^k*(1-r))]
    have b := binomial_derivative_bound hr hr1.le hn1
    calc
      _ ≤ (2*(1-r))*n*r^(n-1)*((n:ℝ)*(1-r)) := by gcongr
      _ ≤ 2*(((n:ℝ)+1)*n*(1-r)^2*r^(n-1)) := by
        nlinarith [mul_nonneg (mul_nonneg hn' (sq_nonneg (1-r))) hp]
      _ ≤ _ := by linarith

end Holland.Counterexample
