-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Holland.Estimates.IntegratedCircle
public import Holland.Counterexample.GreenApplications
import Mathlib.Tactic

/-! # The positive-real normalized coefficient estimates at q=4 and q>3 -/

@[expose] public noncomputable section
namespace Holland.Estimates
open MeasureTheory Set

theorem finite_power_energy {F : ℂ → ℂ} {a : ℕ → ℂ} (hF : Bloch F)
    (ht : HasTaylorCoefficients F a) (hp : ∀ z ∈ disc, 0 < (F z).re) (h0 : (F 0).re=1)
    {q : ℝ} (hq : 3 < q) (s : Finset ℕ) :
    ∑ n ∈ s, ‖a (n+1)‖^q * radialMoment ((n:ℝ)+1) q ≤
      (blochSemi F)^(q-2) * ((q-1)^2/(2*(q-3))) := by
  let α := 2/(q-1)
  have hq1 : 0 < q-1 := by linarith
  have hα : α ∈ Ioo 0 1 := ⟨div_pos (by norm_num) hq1, (div_lt_one hq1).mpr (by linarith)⟩
  obtain ⟨hi,hg⟩ := Holland.Counterexample.Green.alpha_global hF.1 hp h0 hα
  have eq : diskEnergyDensity F α =
      fun r => Holland.Counterexample.Green.energyMean F α r*(Real.log (1/r)*r) := by
    funext r
    dsimp only [diskEnergyDensity,Holland.Counterexample.Green.energyMean,Holland.Counterexample.Green.u,
      Holland.Counterexample.Green.point]
    ring
  have c : 1/(α*(1-α)) = (q-1)^2/(2*(q-3)) := by
    have hq3 : q-3 ≠ 0 := by linarith
    rw [show 1-α = (q-3)/(q-1) by dsimp [α]; field_simp; ring]
    dsimp [α]
    field_simp [hq3,hq1.ne'] <;> ring
  rw [c] at hg
  rw [← eq] at hi hg
  exact integrated_circle_bound hF ht hp h0 hq.le hi hg s

theorem quarticMoment_four (n : ℕ) : radialMoment ((n:ℝ)+1) 4 = quarticMoment ((n:ℝ)+1) := by
  rw [← quartic_integral n]
  unfold radialMoment radialDensity
  have eq (t : ℝ) : t^((4:ℝ)*(((n:ℝ)+1)-1)/2) = t^(2*n) := by
    rw [show (4:ℝ)*(((n:ℝ)+1)-1)/2 = ((2*n:ℕ):ℝ) by push_cast; ring,Real.rpow_natCast]
  simp only [eq]
  norm_num

theorem normalized_quartic {F : ℂ → ℂ} {a : ℕ → ℂ} (hF : Bloch F)
    (ht : HasTaylorCoefficients F a) (hp : ∀ z ∈ disc, 0 < (F z).re) (h0 : (F 0).re=1) :
    Summable (fun n : ℕ => ‖a (n+1)‖^4) ∧ ∑' n : ℕ, ‖a (n+1)‖^4 ≤ 48*(blochSemi F)^2 := by
  have h := quartic_of_radial a (blochSemi F) 1 (fun s => by
    have b := finite_power_energy hF ht hp h0 (by norm_num : (3:ℝ)<4) s
    simp_rw [quarticMoment_four] at b
    norm_num at b ⊢
    linarith)
  simpa using h

theorem normalized_power {F : ℂ → ℂ} {a : ℕ → ℂ} (hF : Bloch F)
    (ht : HasTaylorCoefficients F a) (hp : ∀ z ∈ disc, 0 < (F z).re) (h0 : (F 0).re=1)
    {q : ℝ} (hq : 3 < q) :
    Summable (fun n : ℕ => ‖a (n+1)‖^q) ∧ ∑' n : ℕ, ‖a (n+1)‖^q ≤
      2*(q-1)^2/(q-3)*(2*Real.sqrt (Real.exp 1))^q*(blochSemi F)^(q-2) := by
  obtain ⟨hs,h⟩ := series_of_kernel (fun n : ℕ => ‖a (n+1)‖^q) (fun n => radialMoment ((n:ℝ)+1) q)
    (c := 1/(4*(2*Real.sqrt (Real.exp 1))^q)) (by positivity) (fun n => Real.rpow_nonneg (norm_nonneg _) _)
    (fun n => (radialMoment_gt (by linarith [Nat.cast_nonneg (α := ℝ) n] : 1 ≤ (n:ℝ)+1) hq.le).le)
    (finite_power_energy hF ht hp h0 hq)
  exact ⟨hs,h.trans_eq (by
    rw [div_div_eq_mul_div,div_one]
    field_simp [show q-3 ≠ 0 by linarith] <;> ring)⟩

end Holland.Estimates
