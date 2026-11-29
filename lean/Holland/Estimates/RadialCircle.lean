-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Holland.Estimates.CircleEnergy
public import Holland.Estimates.TaylorTrace
import Mathlib.Tactic

/-! # The circle estimate for the actual Taylor coefficients of a Bloch function -/

@[expose] public noncomputable section
namespace Holland.Estimates
open MeasureTheory Set
open scoped Classical

/-- Equation (14), also at q=3. Frequencies are indexed as n+1, corresponding
to frequency n in the derivative. The real part is normalized at the origin. -/
theorem radial_circle_bound {F : ℂ → ℂ} {a : ℕ → ℂ} (hF : Bloch F)
    (ht : HasTaylorCoefficients F a) (hp : ∀ z ∈ disc, 0 < (F z).re) (h0 : (F 0).re=1)
    {r q : ℝ} (hr : r ∈ Ico 0 1) (hq : 3 ≤ q) (s : Finset ℕ) :
    ∑ n ∈ s, (((n:ℝ)+1)^q * ‖a (n+1)‖^q * r^(q*n)) ≤
      (blochSemi F/(1-r^2))^(q-2) *
      ∫ x : Torus, ‖deriv F ((r:ℂ)*fourier 1 x)‖^2 /
        (F ((r:ℂ)*fourier 1 x)).re^(2-2/(q-1)) ∂haar := by
  let point (x : Torus) := (r:ℂ)*fourier 1 x
  let f := derivativeTrace hF.1 hr
  let u (x : Torus) := (F (point x)).re
  have pc : Continuous point := continuous_const.mul (fourier 1).continuous
  have hc : Continuous u := Complex.continuous_re.comp (hF.1.continuousOn.comp_continuous pc (radial_mem hr))
  have pn (x : Torus) : ‖point x‖ = r := by
    simp [point,norm_mul,(show ‖fourier 1 x‖=1 from Circle.norm_coe _),Real.norm_eq_abs,abs_of_nonneg hr.1]
  have denom : 0 < 1-r^2 := by nlinarith [sq_lt_sq' (by linarith [hr.1] : -1 < r) hr.2]
  have major (x : Torus) : ‖f x‖ ≤ blochSemi F/(1-r^2) := by
    apply (le_div_iff₀ denom).mpr
    have h := le_csSup hF.2 (show blochWeight F (point x) ∈ blochWeight F '' disc from ⟨point x,radial_mem hr x,rfl⟩)
    change ‖deriv F (point x)‖*(1-r^2) ≤ sSup (blochWeight F '' disc)
    simpa only [blochWeight,pn,mul_comm] using h
  let S := s.image (fun n : ℕ => (n:ℤ))
  have bound := circle_energy f u hc (fun x => hp _ (radial_mem hr x))
    ((realpart_mean hF.1 ht hr).trans h0) ((norm_nonneg (f 0)).trans (major 0)) major hq S
  change _ ≤ _ * ∫ x, ‖f x‖^2/(u x)^(2-2/(q-1)) ∂haar
  refine le_trans (le_of_eq ?_) bound
  rw [Finset.sum_image (fun _ _ _ _ hn => Int.ofNat_inj.mp hn)]
  apply Finset.sum_congr rfl
  intro n _
  rw [show fourierCoeff (T := (1:ℝ)) f (n:ℤ) = _ from trace_coeff hF.1 ht hr n]
  have hn : ‖(n:ℂ)+1‖ = (n:ℝ)+1 := by
    rw [← Nat.cast_one (R := ℂ),← Nat.cast_add,Complex.norm_natCast,Nat.cast_add,Nat.cast_one]
  simp only [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr.1,hn]
  rw [Real.mul_rpow (mul_nonneg (norm_nonneg _) (by positivity)) (pow_nonneg hr.1 _),
    Real.mul_rpow (norm_nonneg _) (by positivity)]
  have eq : (r^n)^q = r^(q*n) := by
    calc
      _ = (r^(n:ℝ))^q := by norm_cast
      _ = _ := by rw [← Real.rpow_mul hr.1,mul_comm]
  rw [eq]
  ring

/-- The full positive-frequency series in (14) converges, with the same bound. -/
theorem radial_circle_series {F : ℂ → ℂ} {a : ℕ → ℂ} (hF : Bloch F)
    (ht : HasTaylorCoefficients F a) (hp : ∀ z ∈ disc, 0 < (F z).re) (h0 : (F 0).re=1)
    {r q : ℝ} (hr : r ∈ Ico 0 1) (hq : 3 ≤ q) :
    let term (n : ℕ) := ((n:ℝ)+1)^q * ‖a (n+1)‖^q * r^(q*n)
    Summable term ∧ ∑' n, term n ≤ (blochSemi F/(1-r^2))^(q-2) *
      ∫ x : Torus, ‖deriv F ((r:ℂ)*fourier 1 x)‖^2 /
        (F ((r:ℂ)*fourier 1 x)).re^(2-2/(q-1)) ∂haar := by
  dsimp only
  have hnonneg (n : ℕ) : 0 ≤ ((n:ℝ)+1)^q * ‖a (n+1)‖^q * r^(q*n) :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (norm_nonneg _) _))
      (Real.rpow_nonneg hr.1 _)
  have hbound := radial_circle_bound hF ht hp h0 hr hq
  exact ⟨summable_of_sum_le hnonneg hbound, Real.tsum_le_of_sum_le hnonneg hbound⟩

end Holland.Estimates
