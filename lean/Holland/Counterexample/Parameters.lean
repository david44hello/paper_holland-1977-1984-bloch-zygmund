-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Holland.Counterexample.Dilation
public import Holland.Counterexample.Laurent
import Mathlib.Analysis.PSeries
import Mathlib.Tactic

/-! # Inductive choice of the lacunary factors and their dilations -/

@[expose] public noncomputable section

namespace Holland.Counterexample.Construction

open Filter

theorem exists_size (B : ℝ) : ∃ R : ℕ, 2 ≤ R ∧ B ≤ harmonicMass R := by
  have hh : Tendsto harmonicMass atTop atTop := by
    change Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, ((i:ℝ)+1)⁻¹) atTop atTop
    simpa only [one_div] using Real.tendsto_sum_range_one_div_nat_succ_atTop
  exact ((eventually_ge_atTop 2).and (hh.eventually_ge_atTop B)).exists

def mass (p : Spectrum) : ℝ := ∑ h ∈ p.coeff.support, p.coeff h

/-- H_R bounds both the preceding mass and the stage index. -/
def threshold (t : ℕ) (p : Spectrum) : ℝ :=
  max 4 (2*((t:ℝ)+1)*max 1 (mass p))

def sizeFor (t : ℕ) (p : Spectrum) : ℕ := (exists_size (threshold t p)).choose

structure Stage where
  radius : ℕ
  polynomial : Spectrum

def exponent (s : Stage) : ℕ := s.radius + 4

def nextStage (t : ℕ) (s : Stage) : Stage :=
  let R := sizeFor t s.polynomial
  let L := 2^(exponent s)
  ⟨s.radius + L * frequency R, s.polynomial * dilate (L:ℕ) (lacunarySquare R)⟩

def state : ℕ → Stage
  | 0 => ⟨0,1⟩
  | n+1 => nextStage n (state n)

def R (t : ℕ) := sizeFor t (state t).polynomial
def ell (t : ℕ) := exponent (state t)
def L (t : ℕ) : ℤ := 2^(ell t)
def q (t : ℕ) : Spectrum := lacunarySquare (R t)
def radius (t : ℕ) := (state t).radius
def density (t : ℕ) := (state t).polynomial

theorem size_ge_two (t : ℕ) : 2 ≤ R t := (exists_size _).choose_spec.1

theorem harmonic_lower (t : ℕ) : threshold t (density t) ≤ harmonicMass (R t) :=
  (exists_size _).choose_spec.2

theorem harmonic_ge_four (t : ℕ) : 4 ≤ harmonicMass (R t) :=
  (le_max_left _ _).trans (harmonic_lower t)

theorem harmonic_ge_stage (t : ℕ) : 2*((t:ℝ)+1) ≤ harmonicMass (R t) := by
  have h : 2*((t:ℝ)+1)*1 ≤ 2*((t:ℝ)+1)*max 1 (mass (density t)) :=
    mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
  exact (by simpa using h : 2*((t:ℝ)+1) ≤ _).trans ((le_max_right _ _).trans (harmonic_lower t))

theorem mass_div_harmonic (t : ℕ) : mass (density t) * (2 / harmonicMass (R t)) ≤
    1 / ((t:ℝ)+1) := by
  have hp := harmonic_ge_four t
  have h := (le_max_right _ _).trans (harmonic_lower t)
  change 2*((t:ℝ)+1)*max 1 (mass (density t)) ≤ _ at h
  rw [← mul_div_assoc, div_le_div_iff₀ (by linarith) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left (le_max_right 1 (mass (density t)))
     (show 0 ≤ 2*((t:ℝ)+1) by positivity)]

theorem dilation_gap (t : ℕ) : 8*((radius t:ℤ)+1) < L t := by
  have hn : radius t < 2^(radius t) := Nat.lt_two_pow_self
  change 8*((radius t:ℤ)+1) < (2:ℤ)^(radius t+4)
  rw [pow_add]
  norm_num
  have h : (radius t:ℤ) < (2:ℤ)^radius t := by exact_mod_cast hn
  omega

theorem density_zero : density 0 = 1 := rfl

theorem density_succ (t : ℕ) : density (t+1) = density t * dilate (L t) (q t) := by
  simp only [density, state, nextStage, L, ell, q, R, Nat.cast_pow, Nat.cast_ofNat]

theorem radius_succ (t : ℕ) :
    radius (t+1) = radius t + 2^(ell t)*frequency (R t) := rfl

theorem radius_strictMono : StrictMono radius := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [radius_succ]
  have hp : 0 < frequency (R i) := pow_pos (by decide) _
  have hprod : 0 < 2^(ell i)*frequency (R i) := Nat.mul_pos (pow_pos (by decide) _) hp
  omega

theorem within_square (t : ℕ) : Within (q t) (frequency (R t)) := by
  intro n hn
  by_contra h
  apply (Finsupp.mem_support_iff.mp hn)
  rw [q, coeff_lacunarySquare]
  refine Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero fun i hi => ?_
  have h₁ := frequency_strictMono.monotone (Finset.mem_range.mp hi).le
  have h₂ := frequency_strictMono.monotone (Finset.mem_range.mp hj).le
  have h₃ : |(frequency j:ℤ) - frequency i| ≤ frequency (R t) := abs_le.mpr ⟨by omega, by omega⟩
  split_ifs with he
  · exact False.elim (h (he ▸ h₃))
  · rfl

end Holland.Counterexample.Construction
