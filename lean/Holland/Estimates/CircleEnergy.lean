-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Holland.Estimates.CircleHolder
import Mathlib.Tactic

/-! # The weighted Fourier coefficient bound on a circle, including q = 3 -/

@[expose] public noncomputable section
namespace Holland.Estimates
open MeasureTheory Set

private theorem factor_power {d u a b : ℝ} (hd : 0 ≤ d) (hu : 0 < u)
    (ha : 0 < a) (hb : 0 < b) (hab : a+b=1) :
    d^(1+a) = d^b*((d^2/u^(2-2*a))^a*(u^(2*a))^b) := by
  have hd2 : (d^2)^a = d^(2*a) := by
    calc
      _ = (d^(2:ℝ))^a := by norm_cast
      _ = _ := (Real.rpow_mul hd (2:ℝ) a).symm
  have r : (2-2*a)*a = 2*a*b := by rw [show b=1-a by linarith]; ring
  rw [Real.div_rpow (sq_nonneg _) (Real.rpow_nonneg hu.le _), hd2,
    ← Real.rpow_mul hu.le, ← Real.rpow_mul hu.le,r,div_mul_cancel₀ _ (Real.rpow_pos_of_pos hu _).ne']
  rw [← Real.rpow_add' hd (by linarith : b+2*a≠0),show b+2*a=1+a by linarith]

/-- The normalized real part u has mean one, and B bounds the modulus
of the continuous complex function on the circle. In (14) the function
is the radial trace of the derivative and B is the radial Bloch bound. -/
theorem circle_energy (f : C(Torus,ℂ)) (u : Torus → ℝ) (hu : Continuous u) (hpos : ∀ x, 0 < u x)
    (hmean : ∫ x, u x ∂haar = 1) {B q : ℝ} (hB : 0 ≤ B) (hf : ∀ x, ‖f x‖ ≤ B)
    (hq : 3 ≤ q) (s : Finset ℤ) :
    ∑ k ∈ s, ‖fourierCoeff (T := (1:ℝ)) f k‖^q ≤
      B^(q-2) * ∫ x, ‖f x‖^2 / (u x)^(2-2/(q-1)) ∂haar := by
  let a := (q-1)⁻¹
  let b := 1-a
  have hq0 : 0 < q-1 := by linarith
  have ha : 0 < a := inv_pos.mpr hq0
  have ha' : a ≤ 1/2 := by dsimp [a]; rw [inv_eq_one_div,div_le_div_iff₀ hq0 (by norm_num)]; linarith
  have hb : 0 < b := by dsimp [b]; linarith
  have hab : a+b=1 := by dsimp [b]; ring
  let w (x : Torus) := ‖f x‖^2/(u x)^(2-2*a)
  let v (x : Torus) := (u x)^(2*a)
  have hw (x : Torus) : 0 ≤ w x := div_nonneg (sq_nonneg _) (Real.rpow_nonneg (hpos x).le _)
  have hv (x : Torus) : 0 ≤ v x := Real.rpow_nonneg (hpos x).le _
  have ws : Continuous w := (f.continuous.norm.pow 2).div
    ((Real.continuous_rpow_const (by linarith : 0 ≤ 2-2*a)).comp hu)
    (fun x => (Real.rpow_pos_of_pos (hpos x) _).ne')
  have vs : Continuous v := (Real.continuous_rpow_const (by positivity : 0 ≤ 2*a)).comp hu
  have hi {g : Torus → ℝ} (hg : Continuous g) : Integrable g haar :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hJ : (∫ x, v x ∂haar) ≤ 1 := by
    have h := mean_power_le u hu (fun x => (hpos x).le)
      (show 2*a ∈ Icc 0 1 from ⟨by positivity,by linarith⟩)
    simpa [hmean,v] using h
  let W := ∫ x, w x ∂haar
  have hW : 0 ≤ W := integral_nonneg hw
  have hh : (∫ x, w x^a*v x^b ∂haar) ≤ W^a := by
    apply (mean_geometric_le w v ws vs hw hv ha hb hab).trans
    exact mul_le_of_le_one_right (Real.rpow_nonneg hW _) (Real.rpow_le_one (integral_nonneg hv) hJ hb.le)
  have hsum : (∫ x, ‖f x‖^(1+a) ∂haar) ≤ B^b*W^a := by
    calc
      _ ≤ ∫ x, B^b*(w x^a*v x^b) ∂haar := by
        apply integral_mono (hi ((Real.continuous_rpow_const (by positivity : 0 ≤ 1+a)).comp f.continuous.norm))
          (hi (continuous_const.mul (((Real.continuous_rpow_const ha.le).comp ws).mul
            ((Real.continuous_rpow_const hb.le).comp vs))))
        intro x
        change ‖f x‖^(1+a) ≤ B^b*((w x)^a*(v x)^b)
        rw [factor_power (norm_nonneg (f x)) (hpos x) ha hb hab]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (norm_nonneg _) (hf x) hb.le)
          (mul_nonneg (Real.rpow_nonneg (hw x) _) (Real.rpow_nonneg (hv x) _))
      _ = B^b*∫ x, w x^a*v x^b ∂haar := integral_const_mul ..
      _ ≤ _ := mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg hB _)
  have e₁ : q/(q-1) = 1+a := by dsimp [a]; field_simp; ring
  have e₂ : b*(q-1) = q-2 := by dsimp [a,b]; field_simp; ring
  have e₃ : a*(q-1) = 1 := inv_mul_cancel₀ hq0.ne'
  have h := Interpolation.hausdorff_young_finset f s (by linarith : 2<q)
  rw [e₁] at h
  apply h.trans
  apply (Real.rpow_le_rpow (integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _) hsum hq0.le).trans_eq
  rw [Real.mul_rpow (Real.rpow_nonneg hB b) (Real.rpow_nonneg hW a),← Real.rpow_mul hB,
    ← Real.rpow_mul hW,e₂,e₃,Real.rpow_one]
  simp [W,w,a,div_eq_mul_inv]

end Holland.Estimates
