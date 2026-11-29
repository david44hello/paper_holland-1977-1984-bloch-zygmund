-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Holland.Estimates.FourierInterpolation
import Mathlib.Tactic

/-! # Three-lines interpolation of the finite Fourier pairing -/

@[expose] public noncomputable section
namespace Holland.Estimates.Interpolation
open MeasureTheory Set Complex Complex.HadamardThreeLines
open scoped Classical

private theorem power_cap {x e : ℝ} (hx : 0 ≤ x) (he : e ∈ Icc 0 1) : x^e ≤ 1+x := by
  rcases le_or_gt x 1 with h | h
  · linarith [Real.rpow_le_one hx h he.1]
  · have l := Real.rpow_le_rpow_of_exponent_le h.le he.2
    rw [Real.rpow_one] at l
    linarith

/-- For a finite set of modes, interpolate under pointwise bounds by the two
positive densities X and Y. This uses the constant one at both endpoints. -/
theorem strip_pair (s : Finset ℤ) (F : ℂ → C(Torus,ℂ)) (v : ℂ → ℤ → ℂ)
    (hF : Differentiable ℂ F) (hv : ∀ k ∈ s, Differentiable ℂ (fun z => v z k))
    (X : C(Torus,ℝ)) (Y : ℤ → ℝ) (hx : ∀ x, 0 ≤ X x) (hy : ∀ k ∈ s, 0 ≤ Y k)
    (hfx : ∀ z ∈ verticalClosedStrip 0 1, ∀ x, ‖F z x‖ ≤ X x ^ (1-z.re/2))
    (hvy : ∀ z ∈ verticalClosedStrip 0 1, ∀ k ∈ s, ‖v z k‖ ≤ Y k ^ (1-z.re/2))
    {z : ℂ} (hz : z ∈ verticalStrip 0 1) :
    ‖pairing s (F z) (v z)‖ ≤ ((∫ x, X x ∂haar)*(∑ k ∈ s,Y k))^(1-z.re/2) := by
  let A := ∫ x, X x ∂haar
  let B := ∑ k ∈ s, Y k
  let P (z : ℂ) := pairing s (F z) (v z)
  have ha : 0 ≤ A := integral_nonneg hx
  have hb : 0 ≤ B := Finset.sum_nonneg hy
  have hi {f : Torus → ℝ} (h : Continuous f) : Integrable f haar :=
    h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have pd : Differentiable ℂ P := pairing_diff s hF hv
  have hbound : BddAbove ((norm ∘ P) '' verticalClosedStrip 0 1) := by
    refine ⟨(∫ x, 1+X x ∂haar)*(∑ k ∈ s, (1+Y k)), ?_⟩
    rintro _ ⟨ζ,hζ,rfl⟩
    have hh : 1-ζ.re/2 ∈ Icc 0 1 := by
      obtain ⟨lo,up⟩ := hζ
      constructor <;> linarith
    apply (pairing_L1 s (F ζ) (v ζ)).trans
    apply mul_le_mul _ _ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      (integral_nonneg fun x => add_nonneg zero_le_one (hx x))
    · apply integral_mono (hi (F ζ).continuous.norm) (hi (continuous_const.add X.continuous))
      exact fun x => (hfx ζ hζ x).trans (power_cap (hx x) hh)
    · exact Finset.sum_le_sum fun k hk => (hvy ζ hζ k hk).trans (power_cap (hy k hk) hh)
  have left (ζ : ℂ) (hζ : ζ ∈ re ⁻¹' ({0} : Set ℝ)) : ‖P ζ‖ ≤ A*B := by
    have he : ζ.re = 0 := hζ
    have hz' : ζ ∈ verticalClosedStrip 0 1 := ⟨by rw [he],by rw [he]; norm_num⟩
    apply (pairing_L1 s (F ζ) (v ζ)).trans
    apply mul_le_mul _ _ (Finset.sum_nonneg fun _ _ => norm_nonneg _) ha
    · exact integral_mono (hi (F ζ).continuous.norm) (hi X.continuous) fun x => by simpa [he] using hfx ζ hz' x
    · exact Finset.sum_le_sum fun k hk => by simpa [he] using hvy ζ hz' k hk
  have right (ζ : ℂ) (hζ : ζ ∈ re ⁻¹' ({1} : Set ℝ)) : ‖P ζ‖ ≤ Real.sqrt (A*B) := by
    have he : ζ.re = 1 := hζ
    have hz' : ζ ∈ verticalClosedStrip 0 1 := ⟨by rw [he]; norm_num,by rw [he]⟩
    have eq : 1-ζ.re/2 = 1/2 := by rw [he]; norm_num
    have sqle {u a : ℝ} (h0 : 0 ≤ u) (ha : 0 ≤ a) (h : u ≤ a^(1-ζ.re/2)) : u^2 ≤ a := by
      rw [eq,← Real.sqrt_eq_rpow] at h
      exact (sq_le_sq' (by linarith [Real.sqrt_nonneg a]) h).trans_eq (Real.sq_sqrt ha)
    apply (pairing_L2 s (F ζ) (v ζ)).trans
    rw [Real.sqrt_mul ha]
    apply mul_le_mul _ _ (Real.sqrt_nonneg _) (Real.sqrt_nonneg A)
    · apply Real.sqrt_le_sqrt
      exact integral_mono (hi ((F ζ).continuous.norm.pow 2)) (hi X.continuous)
        (fun x => sqle (norm_nonneg _) (hx x) (hfx ζ hz' x))
    · exact Real.sqrt_le_sqrt (Finset.sum_le_sum fun k hk => sqle (norm_nonneg _) (hy k hk) (hvy ζ hz' k hk))
  have hp := norm_le_interp_of_mem_verticalClosedStrip₀₁' P (z := z)
    (show z ∈ verticalClosedStrip 0 1 from ⟨hz.1.le,hz.2.le⟩) pd.diffContOnCl hbound left right
  change ‖P z‖ ≤ (A*B)^(1-z.re/2)
  refine hp.trans_eq ?_
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (mul_nonneg ha hb)]
  have hpos : 0 < 1-z.re := sub_pos.mpr hz.2
  have hpos' : 0 < z.re := hz.1
  rw [← Real.rpow_add' (mul_nonneg ha hb) (by positivity : 1-z.re+1/2*z.re ≠ 0)]
  congr 1
  ring

end Holland.Estimates.Interpolation
