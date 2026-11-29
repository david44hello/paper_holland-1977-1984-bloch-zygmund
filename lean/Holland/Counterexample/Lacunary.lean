-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic

/-! # Frequencies and weights of the lacunary analytic square -/

@[expose] public noncomputable section

namespace Holland.Counterexample

/-- Zero-based index for the frequencies 16, 256, … . -/
def frequency (i : ℕ) : ℕ := 16 ^ (i + 1)

theorem frequency_succ (i : ℕ) : frequency (i + 1) = 16 * frequency i := by
  simp [frequency, pow_succ, mul_comm]

theorem frequency_strictMono : StrictMono frequency := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [frequency_succ]
  have hp : 0 < frequency i := pow_pos (by decide) _
  omega

theorem frequency_gap {i j : ℕ} (h : i < j) : frequency i + 240 ≤ frequency j := by
  have hlo : 16 ≤ frequency i := frequency_strictMono.monotone (Nat.zero_le i)
  have hhi := frequency_strictMono.monotone (show i+1 ≤ j by omega)
  rw [frequency_succ] at hhi
  omega

theorem lag_bounds {i j : ℕ} (h : i < j) :
    2 ^ (4*j+3) < frequency j - frequency i ∧
    frequency j - frequency i < 2 ^ (4*j+4) := by
  have upper : 16 * frequency i ≤ frequency j := by
    rw [← frequency_succ]
    exact frequency_strictMono.monotone h
  have lower : 0 < frequency i := pow_pos (by decide) _
  have eqFreq : frequency j = 2 * 2^(4*j+3) := by
    simp only [frequency, pow_succ]
    rw [show 16 = 2^4 by decide, ← pow_mul]
    ring
  rw [show 2^(4*j+4) = 2*2^(4*j+3) by rw [pow_succ]; omega]
  omega

theorem lag_injective {i j a b : ℕ} (hij : i < j) (hab : a < b)
    (he : frequency j - frequency i = frequency b - frequency a) : i = a ∧ j = b := by
  have separate {x y u v : ℕ} (hxy : x < y) (huv : u < v) (hyv : y < v) :
      frequency y - frequency x < frequency v - frequency u := by
    have h₁ := (lag_bounds hxy).2
    have h₂ := (lag_bounds huv).1
    have h₃ : (2:ℕ)^(4*y+4) ≤ 2^(4*v+3) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hjb : j = b := by
    rcases lt_trichotomy j b with h | h | h
    · exact False.elim ((separate hij hab h).ne he)
    · exact h
    · exact False.elim ((separate hab hij h).ne he.symm)
  subst b
  have hx := frequency_strictMono hij
  have hy := frequency_strictMono hab
  exact ⟨frequency_strictMono.injective (by omega), rfl⟩

def harmonicMass (R : ℕ) : ℝ := ∑ i ∈ Finset.range R, ((i:ℝ)+1)⁻¹

def amplitude (R i : ℕ) : ℝ := (Real.sqrt (harmonicMass R))⁻¹ * (Real.sqrt ((i:ℝ)+1))⁻¹

theorem harmonicMass_pos {R : ℕ} (hR : 0 < R) : 0 < harmonicMass R := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hR)
  unfold harmonicMass
  rw [Finset.sum_range_succ]
  positivity

theorem amplitude_sq {R : ℕ} (hR : 0 < R) (i : ℕ) :
    amplitude R i ^ 2 = (harmonicMass R)⁻¹ * ((i:ℝ)+1)⁻¹ := by
  rw [amplitude, mul_pow, inv_pow, inv_pow, Real.sq_sqrt (harmonicMass_pos hR).le,
    Real.sq_sqrt (by positivity)]

theorem amplitude_sq_sum {R : ℕ} (hR : 0 < R) :
    ∑ i ∈ Finset.range R, amplitude R i ^ 2 = 1 := by
  simp_rw [amplitude_sq hR]
  rw [← Finset.mul_sum]
  exact inv_mul_cancel₀ (harmonicMass_pos hR).ne'

private theorem inv_sqrt_step (x : ℝ) (hx : 0 ≤ x) :
    (Real.sqrt (x+1))⁻¹ ≤ 2 * (Real.sqrt (x+1) - Real.sqrt x) := by
  have hp : 0 < Real.sqrt (x+1) := Real.sqrt_pos.2 (by linarith)
  have ha := Real.sq_sqrt hx
  have hb := Real.sq_sqrt (show 0 ≤ x+1 by linarith)
  rw [inv_eq_one_div, div_le_iff₀ hp]
  nlinarith [sq_nonneg (Real.sqrt (x+1) - Real.sqrt x)]

theorem sum_inv_sqrt (j : ℕ) :
    ∑ i ∈ Finset.range j, (Real.sqrt ((i:ℝ)+1))⁻¹ ≤ 2*Real.sqrt j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    linarith [inv_sqrt_step j (Nat.cast_nonneg j)]

/-- Sum of the positive Fourier contributions with fixed upper index. -/
theorem amplitude_block_lt {R : ℕ} (hR : 0 < R) (j : ℕ) :
    amplitude R j * (∑ i ∈ Finset.range j, amplitude R i) < 2 / harmonicMass R := by
  have hH := harmonicMass_pos hR
  have hr := Real.sqrt_pos.2 hH
  have hj : 0 < Real.sqrt ((j:ℝ)+1) := Real.sqrt_pos.2 (by positivity)
  have strict : (∑ i ∈ Finset.range j, (Real.sqrt ((i:ℝ)+1))⁻¹) < 2 * Real.sqrt ((j:ℝ)+1) :=
    lt_of_le_of_lt (sum_inv_sqrt j) (by nlinarith [Real.sqrt_lt_sqrt (Nat.cast_nonneg j) (show (j:ℝ) < j+1 by linarith)])
  simp only [amplitude, ← Finset.mul_sum]
  have hh := Real.sq_sqrt hH.le
  field_simp [hr.ne', hj.ne', hH.ne']
  simp only [one_div, hh]
  nlinarith [mul_lt_mul_of_pos_left strict hH]

end Holland.Counterexample
