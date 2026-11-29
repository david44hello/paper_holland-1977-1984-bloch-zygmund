-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Holland.Estimates.CubicIntegration
public import Holland.Estimates.BlochPowers
import Mathlib.Tactic

/-! # Homogeneity and the zero-seminorm case for the logarithmic cubic bound -/

@[expose] public noncomputable section
namespace Holland.Estimates
open MeasureTheory Set

/-- The weighted disk estimate (16) is needed only for positive seminorm and
unit real part at zero. The coefficient estimate below covers every seminorm. -/
def CubicGreenBound : Prop :=
  ∀ F : ℂ → ℂ, Bloch F → (∀ z ∈ disc, 0 < (F z).re) → (F 0).re=1 →
    0 < blochSemi F → ∀ ε : ℝ, 0 < ε →
      IntervalIntegrable (weightedGreen F (blochSemi F) (1+ε)) volume 0 1 ∧
      (∫ r in (0:ℝ)..1, weightedGreen F (blochSemi F) (1+ε) r) ≤ 2*(1+ε)/ε

private theorem normalized_cubic (green : CubicGreenBound) {F : ℂ → ℂ} {a : ℕ → ℂ}
    (hF : Bloch F) (ht : HasTaylorCoefficients F a) (hpos : ∀ z ∈ disc, 0 < (F z).re)
    (h0 : (F 0).re=1) {ε : ℝ} (hε : 0 < ε) :
    let term (n : ℕ) := ‖a (n+1)‖^3/(frequencyLog (blochSemi F) ((n:ℝ)+1))^(1+ε)
    Summable term ∧ (∑' n, term n) ≤ 64*Real.exp (3/2)*(1+ε)/ε * blochSemi F := by
  have hM : 0 ≤ blochSemi F := by
    have hz : (0:ℂ) ∈ disc := by simp [disc]
    have hh := le_csSup hF.2 (show blochWeight F 0 ∈ blochWeight F '' disc from ⟨0,hz,rfl⟩)
    exact (by simpa [blochWeight] using norm_nonneg (deriv F 0) : 0 ≤ blochWeight F 0).trans hh
  rcases hM.eq_or_lt with hz | hM
  · obtain ⟨hs,hb⟩ := normalized_quartic hF ht hpos h0
    rw [← hz] at hb
    have hh (j : ℕ) : ‖a (j+1)‖ = 0 := by
      have h := hs.sum_le_tsum {j} (fun _ _ => by positivity)
      simp only [Finset.sum_singleton] at h
      have hle : ‖a (j+1)‖^4 ≤ 0 := h.trans (by simpa using hb)
      by_contra hn
      exact (pow_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hn)) 4).not_ge hle
    simp [hh,← hz]
  · obtain ⟨hi,he⟩ := green F hF hpos h0 hM ε hε
    exact cubic_from_green hF ht hpos h0 hε hM.le hi he

theorem cubic_coefficients_of_green (green : CubicGreenBound) {F : ℂ → ℂ} {a : ℕ → ℂ}
    (hF : Bloch F) (ht : HasTaylorCoefficients F a) (hp : ∀ z ∈ disc, 0 < (F z).re)
    {ε : ℝ} (hε : 0 < ε) :
    let M := blochSemi F
    let u := (F 0).re
    let term (n : ℕ) := ‖a (n+1)‖^3 /
      (1+Real.log (1+M/(2*u)*Real.log (16*((n:ℝ)+1))))^(1+ε)
    Summable term ∧ (∑' n,term n) ≤ 64*Real.exp (3/2)*(1+ε)/ε*M*u^2 := by
  let u := (F 0).re
  let M := blochSemi F
  have hu : 0 < u := hp 0 (by simp [disc])
  obtain ⟨hg,htg,hp',h0,hM⟩ := normalize_data hF ht hp
  obtain ⟨hs,h⟩ := normalized_cubic green hg htg hp' h0 hε
  rw [hM] at hs h
  let b := normalizedCoeff a u
  let D (n : ℕ) := (1+Real.log (1+M/(2*u)*Real.log (16*((n:ℝ)+1))))^(1+ε)
  have eq (n : ℕ) : (frequencyLog (M/u) ((n:ℝ)+1))^(1+ε) = D n := by
    unfold frequencyLog D
    rw [show M/u/2 = M/(2*u) by ring]
  let v (n : ℕ) := ‖b (n+1)‖^3/(frequencyLog (M/u) ((n:ℝ)+1))^(1+ε)
  let K := 64*Real.exp (3/2)*(1+ε)/ε
  change Summable v at hs
  change (∑' n,v n) ≤ K*(M/u) at h
  have scale (n : ℕ) : v n * u^3 = ‖a (n+1)‖^3/D n := by
    dsimp only [v,b]
    rw [normalizedCoeff_norm a hu,eq,div_pow]
    calc
      _ = (‖a (n+1)‖^3/u^3*u^3)/D n := by ring
      _ = _ := by rw [div_mul_cancel₀ _ (pow_ne_zero _ hu.ne')]
  change Summable (fun n : ℕ => ‖a (n+1)‖^3/D n) ∧ _ ≤ K*M*u^2
  refine ⟨(hs.mul_right (u^3)).congr scale,?_⟩
  calc
    _ = (∑' n,v n)*u^3 := (tsum_congr (fun n => (scale n).symm)).trans (hs.tsum_mul_right _)
    _ ≤ (K*(M/u))*u^3 := mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by field_simp <;> ring

end Holland.Estimates
