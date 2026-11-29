-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Holland.Estimates.RadialMoment
public import Holland.Estimates.RadialCircle
public import Holland.Estimates.GreenRadial
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic

/-! # Integrating the circle-coefficient inequality with the disk Green weight -/

@[expose] public noncomputable section
namespace Holland.Estimates
open MeasureTheory Set

def diskEnergyDensity (F : ℂ → ℂ) (α r : ℝ) :=
  (∫ x : Torus, ‖deriv F ((r:ℂ)*fourier 1 x)‖^2 / (F ((r:ℂ)*fourier 1 x)).re^(2-α) ∂haar) *
    Real.log (1/r)*r

def radialCoefficientDensity (n : ℕ) (q r : ℝ) := r^(q*n)*(1-r^2)^(q-2)*(Real.log (1/r)*r)

theorem radialCoefficientDensity_cont (n : ℕ) {q : ℝ} (hq : 3 ≤ q) : Continuous (radialCoefficientDensity n q) := by
  exact ((Real.continuous_rpow_const (mul_nonneg (by linarith : 0 ≤ q) (Nat.cast_nonneg n))).mul
    ((Real.continuous_rpow_const (by linarith : 0 ≤ q-2)).comp
      (continuous_const.sub (continuous_id.pow 2)))).mul (greenWeight_cont zero_lt_one)

theorem radialDensity_square (n : ℕ) (q r : ℝ) (hr : r ∈ Icc 0 1) :
    radialDensity ((n:ℝ)+1) q (r^2)*(2*r) = 4*radialCoefficientDensity n q r := by
  have e : (r^2)^(q*n/2) = r^(q*n) := by
    calc
      _ = (r^(2:ℝ))^(q*n/2) := by norm_cast
      _ = _ := by rw [← Real.rpow_mul hr.1]; congr 1; ring
  dsimp only [radialDensity,radialCoefficientDensity]
  rw [add_sub_cancel_right,e,one_div,Real.log_inv,Real.log_pow,one_div,Real.log_inv]
  push_cast
  ring

theorem raw_integral (n : ℕ) (q : ℝ) :
    ((n:ℝ)+1)^q * (∫ r in (0:ℝ)..1, radialCoefficientDensity n q r) = radialMoment ((n:ℝ)+1) q := by
  let g := radialDensity ((n:ℝ)+1) q
  have subst := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (a := 0) (b := 1)
    (f := fun r : ℝ => r^2) (f' := fun r => 2*r) (g := g) (continuous_id.pow 2).continuousOn
    (fun r _ => by simpa using hasDerivAt_pow 2 r) (fun r hr => by
      have hr' : 0 < r := by simpa using hr.1
      positivity)
  have he (r : ℝ) (hr : r ∈ uIcc 0 1) :
      ((g ∘ fun r : ℝ => r^2) r)*(2*r) = 4*radialCoefficientDensity n q r :=
    radialDensity_square n q r (by simpa [uIcc_of_le zero_le_one] using hr)
  rw [intervalIntegral.integral_congr he,intervalIntegral.integral_const_mul] at subst
  simp only [zero_pow (by decide : (2:ℕ)≠0),one_pow] at subst
  unfold radialMoment
  change _ = ((n:ℝ)+1)^q/4*(∫ t in (0:ℝ)..1,g t)
  rw [← subst]; ring

theorem radial_energy_point {F : ℂ → ℂ} {a : ℕ → ℂ} (hF : Bloch F)
    (ht : HasTaylorCoefficients F a) (hp : ∀ z ∈ disc, 0 < (F z).re) (h0 : (F 0).re=1)
    {q : ℝ} (hq : 3 ≤ q) (s : Finset ℕ) {r : ℝ} (hr : r ∈ Ioo 0 1) :
    ∑ n ∈ s, (((n:ℝ)+1)^q*‖a (n+1)‖^q * radialCoefficientDensity n q r) ≤
      (blochSemi F)^(q-2)*diskEnergyDensity F (2/(q-1)) r := by
  have hM : 0 ≤ blochSemi F := by
    have hz : (0:ℂ) ∈ disc := by simp [disc]
    have := le_csSup hF.2 (show blochWeight F 0 ∈ blochWeight F '' disc from ⟨0,hz,rfl⟩)
    simpa [blochWeight,blochSemi] using (show 0 ≤ sSup (blochWeight F '' disc) from
      (by simpa [blochWeight] using norm_nonneg (deriv F 0) : 0 ≤ blochWeight F 0).trans this)
  let d := 1-r^2
  let w := Real.log (1/r)*r
  have hd : 0 < d := by dsimp [d]; nlinarith [sq_lt_sq' (by linarith [hr.1] : -1<r) hr.2]
  have hw : 0 ≤ w := mul_nonneg (Real.log_nonneg ((le_div_iff₀ hr.1).mpr (by linarith [hr.2]))) hr.1.le
  have h := radial_circle_bound hF ht hp h0 ⟨hr.1.le,hr.2⟩ hq s
  have hm := mul_le_mul_of_nonneg_right h (mul_nonneg (Real.rpow_nonneg hd.le (q-2)) hw)
  rw [Finset.sum_mul, Real.div_rpow hM hd.le] at hm
  convert hm using 1
  · apply Finset.sum_congr rfl
    intro n _
    dsimp [radialCoefficientDensity,d,w]; ring
  · have cancel (A D L W : ℝ) (hD : D ≠ 0) : (A/D*L)*(D*W) = A*(L*W) := by
      field_simp
    rw [cancel _ _ _ _ (Real.rpow_pos_of_pos hd (q-2)).ne']
    dsimp only [diskEnergyDensity,w]
    ring

/-- Equation (15) with an explicit bound C for the normalized Green integral.
The same proof applies at q=3 whenever the displayed energy is finite. -/
theorem integrated_circle_bound {F : ℂ → ℂ} {a : ℕ → ℂ} (hF : Bloch F)
    (ht : HasTaylorCoefficients F a) (hp : ∀ z ∈ disc, 0 < (F z).re) (h0 : (F 0).re=1)
    {q C : ℝ} (hq : 3 ≤ q)
    (hi : IntervalIntegrable (diskEnergyDensity F (2/(q-1))) volume 0 1)
    (hC : (∫ r in (0:ℝ)..1, diskEnergyDensity F (2/(q-1)) r) ≤ C) (s : Finset ℕ) :
    ∑ n ∈ s, ‖a (n+1)‖^q * radialMoment ((n:ℝ)+1) q ≤ (blochSemi F)^(q-2)*C := by
  let c (n : ℕ) := ((n:ℝ)+1)^q*‖a (n+1)‖^q
  have ci (n : ℕ) : IntervalIntegrable (fun r => c n*radialCoefficientDensity n q r) volume 0 1 :=
    ((radialCoefficientDensity_cont n hq).intervalIntegrable ..).const_mul (c n)
  have ciSum : IntervalIntegrable (fun r => ∑ n ∈ s, c n*radialCoefficientDensity n q r) volume 0 1 := by
    exact (continuous_finsetSum s (fun n _ => continuous_const.mul (radialCoefficientDensity_cont n hq))).intervalIntegrable ..
  have hM : 0 ≤ blochSemi F := by
    have hz : (0:ℂ) ∈ disc := by simp [disc]
    have := le_csSup hF.2 (show blochWeight F 0 ∈ blochWeight F '' disc from ⟨0,hz,rfl⟩)
    simpa [blochWeight,blochSemi] using (show 0 ≤ sSup (blochWeight F '' disc) from
      (by simpa [blochWeight] using norm_nonneg (deriv F 0) : 0 ≤ blochWeight F 0).trans this)
  have eq (n : ℕ) : ‖a (n+1)‖^q * radialMoment ((n:ℝ)+1) q =
      ∫ r in (0:ℝ)..1, c n*radialCoefficientDensity n q r := by
    rw [← raw_integral,intervalIntegral.integral_const_mul]; dsimp [c]; ring
  simp_rw [eq]
  rw [← intervalIntegral.integral_finsetSum (fun n _ => ci n)]
  calc
    _ ≤ ∫ r in (0:ℝ)..1, (blochSemi F)^(q-2)*diskEnergyDensity F (2/(q-1)) r := by
      apply intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
        ciSum (hi.const_mul _)
      intro r hr
      exact radial_energy_point hF ht hp h0 hq s hr
    _ = _ := intervalIntegral.integral_const_mul ..
    _ ≤ _ := mul_le_mul_of_nonneg_left hC (Real.rpow_nonneg hM _)

end Holland.Estimates
