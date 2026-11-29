-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! # The fourth-power kernel and the factor 48 in Theorem 1.2(i) -/

@[expose] public noncomputable section
namespace Holland.Estimates

def quarticMoment (x : ℝ) :=
  x^4/4 * (1/(2*x-1)^2 - 2/(2*x)^2 + 1/(2*x+1)^2)

theorem quarticMoment_eq {x : ℝ} (hx : 1 ≤ x) :
    quarticMoment x = 3/32 + (20*x^2-3)/(32*(4*x^2-1)^2) := by
  have ha : 2*x-1 ≠ 0 := by linarith
  have hb : 2*x ≠ 0 := by linarith
  have hc : 2*x+1 ≠ 0 := by linarith
  have hd : 4*x^2-1 ≠ 0 := by nlinarith [mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 1) hx]
  unfold quarticMoment
  generalize hA : 2*x-1 = A at ha ⊢
  generalize hC : 2*x+1 = C at hc ⊢
  generalize hD : 4*x^2-1 = D at hd ⊢
  generalize hB : 2*x = B at hb ⊢
  field_simp [ha,hb,hc,hd]
  subst A
  subst B
  subst C
  subst D
  ring

theorem quarticMoment_gt {x : ℝ} (hx : 1 ≤ x) : 3/32 < quarticMoment x := by
  rw [quarticMoment_eq hx]
  have hs : (1:ℝ) ≤ x^2 := by nlinarith [mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 1) hx]
  have hn : 0 < 20*x^2-3 := by linarith
  have hd : 0 < 4*x^2-1 := by linarith
  exact lt_add_of_pos_right _ (div_pos hn (by positivity))

/-- A finite radial energy estimate implies both summability and the asserted
numerical bound. This also applies to the general-q and weighted endpoint
calculations when their individual kernel estimates are available. -/
theorem series_of_kernel (a weight : ℕ → ℝ) {c B : ℝ} (hc : 0 < c)
    (ha : ∀ n, 0 ≤ a n) (hlower : ∀ n, c ≤ weight n)
    (henergy : ∀ s : Finset ℕ, ∑ n ∈ s, a n * weight n ≤ B) :
    Summable a ∧ ∑' n, a n ≤ B/c := by
  have finiteBound (s : Finset ℕ) : ∑ n ∈ s, a n ≤ B/c := by
    apply (le_div_iff₀ hc).mpr
    rw [Finset.sum_mul]
    exact (Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_left (hlower n) (ha n)).trans (henergy s)
  exact ⟨summable_of_sum_le ha finiteBound, Real.tsum_le_of_sum_le ha finiteBound⟩

theorem quartic_of_radial (a : ℕ → ℂ) (M u : ℝ)
    (henergy : ∀ s : Finset ℕ, ∑ n ∈ s, ‖a (n+1)‖^4 * quarticMoment ((n:ℝ)+1) ≤
      9/2 * M^2 * u^2) :
    Summable (fun n : ℕ => ‖a (n+1)‖^4) ∧ ∑' n : ℕ, ‖a (n+1)‖^4 ≤ 48*M^2*u^2 := by
  obtain ⟨hs,h⟩ := series_of_kernel (fun n : ℕ => ‖a (n+1)‖^4)
    (fun n : ℕ => quarticMoment ((n:ℝ)+1)) (c := 3/32) (by norm_num) (fun _ => by positivity)
    (fun n => (quarticMoment_gt (by linarith [Nat.cast_nonneg (α := ℝ) n] : 1 ≤ (n:ℝ)+1)).le) henergy
  exact ⟨hs, h.trans_eq (by ring)⟩

end Holland.Estimates
