-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! # Radial levels of the logarithmic scale in the cubic endpoint estimate -/

@[expose] public noncomputable section

namespace Holland.Counterexample.Endpoint

open Set

def logScale (M r : ℝ) : ℝ :=
  1 + Real.log (1 + M/2 * Real.log ((1+r)/(1-r)))

@[simp] theorem logScale_zero (M : ℝ) : logScale M 0 = 1 := by simp [logScale]

theorem logScale_strictMonoOn {M : ℝ} (hM : 0 < M) :
    StrictMonoOn (logScale M) (Ico 0 1) := by
  intro r hr s hs hrs
  have dr : 0 < 1-r := sub_pos.mpr hr.2
  have ds : 0 < 1-s := sub_pos.mpr hs.2
  have hl : 1 ≤ (1+r)/(1-r) := (le_div_iff₀ dr).mpr (by linarith [hr.1])
  have hratio : (1+r)/(1-r) < (1+s)/(1-s) :=
    (div_lt_div_iff₀ dr ds).mpr (by nlinarith)
  have hlin := Real.log_lt_log (zero_lt_one.trans_le hl) hratio
  have harg : 1 + M/2 * Real.log ((1+r)/(1-r)) < 1 + M/2 * Real.log ((1+s)/(1-s)) := by
    linarith [mul_lt_mul_of_pos_left hlin (show 0 < M/2 by positivity)]
  have hn := Real.log_nonneg hl
  have hp : 0 < 1 + M/2 * Real.log ((1+r)/(1-r)) := by positivity
  unfold logScale
  linarith [Real.log_lt_log hp harg]

/-- Radius giving a prescribed level y. -/
def levelRadius (M y : ℝ) : ℝ :=
  let A := Real.exp ((2/M) * (Real.exp (y-1)-1))
  (A-1)/(A+1)

theorem levelRadius_spec {M y : ℝ} (hM : 0 < M) (hy : 1 ≤ y) :
    levelRadius M y ∈ Ico 0 1 ∧ logScale M (levelRadius M y) = y := by
  let A := Real.exp ((2/M) * (Real.exp (y-1)-1))
  have hA : 1 ≤ A :=
    Real.one_le_exp (mul_nonneg (by positivity) (sub_nonneg.mpr (Real.one_le_exp (sub_nonneg.mpr hy))))
  have hd : 0 < A+1 := by linarith
  have hR : (A-1)/(A+1) < 1 := (div_lt_iff₀ hd).mpr (by linarith)
  change (A-1)/(A+1) ∈ Ico 0 1 ∧ logScale M ((A-1)/(A+1)) = y
  refine ⟨⟨div_nonneg (sub_nonneg.mpr hA) hd.le, hR⟩, ?_⟩
  have hratio : (1+(A-1)/(A+1))/(1-(A-1)/(A+1)) = A := by
    apply (div_eq_iff (sub_pos.mpr hR).ne').mpr
    field_simp [hd.ne'] <;> ring
  have hlog : Real.log A = (2/M) * (Real.exp (y-1)-1) := Real.log_exp _
  have hcancel : 1 + M/2 * ((2/M) * (Real.exp (y-1)-1)) = Real.exp (y-1) := by
    field_simp [hM.ne'] <;> ring
  rw [logScale,hratio,hlog,hcancel,Real.log_exp]
  ring

/-- The square root in the radial sublevel set squares the limiting radius. -/
theorem sqrt_sublevel_subset {M R y : ℝ} (hM : 0 < M) (hR : R ∈ Ico 0 1)
    (hRy : logScale M R = y) :
    {r ∈ Ioo (0:ℝ) 1 | logScale M (Real.sqrt r) ≤ y} ⊆ Ioc 0 (R^2) := by
  rintro r ⟨hr,hle⟩
  have hs : Real.sqrt r ∈ Ico 0 1 :=
    ⟨Real.sqrt_nonneg _, by simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt hr.1.le hr.2⟩
  have hsr : Real.sqrt r ≤ R := by
    by_contra! hlt
    have h := logScale_strictMonoOn hM hR hs hlt
    exact (not_lt_of_ge hle) (hRy ▸ h)
  refine ⟨hr.1, ?_⟩
  calc
    r = (Real.sqrt r)^2 := (Real.sq_sqrt hr.1.le).symm
    _ ≤ R^2 := pow_le_pow_left₀ hs.1 hsr 2

theorem exists_level {M y : ℝ} (hM : 0 < M) (hy : 1 ≤ y) :
    ∃ R ∈ Ico (0:ℝ) 1, logScale M R = y ∧
      {r ∈ Ioo (0:ℝ) 1 | logScale M (Real.sqrt r) ≤ y} ⊆ Ioc 0 (R^2) := by
  obtain ⟨hR,hRy⟩ := levelRadius_spec hM hy
  exact ⟨levelRadius M y, hR, hRy, sqrt_sublevel_subset hM hR hRy⟩

end Holland.Counterexample.Endpoint
