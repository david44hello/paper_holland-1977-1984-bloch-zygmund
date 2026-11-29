-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Holland.Counterexample.AnalyticFactor
import Mathlib.Tactic

/-! # Small analytic blocks with a normalized square of arbitrarily large energy -/

@[expose] public noncomputable section

namespace Holland.Counterexample.AnalyticFactor

open MeasureTheory Filter
open Construction

def degreeBound (p : Spectrum) : ℕ := p.coeff.support.sup Int.natAbs

theorem within_degreeBound (p : Spectrum) : Within p (degreeBound p) := by
  intro k hk
  have h : k.natAbs ≤ degreeBound p := Finset.le_sup hk
  simpa only [Int.natCast_natAbs] using (show (k.natAbs : ℤ) ≤ (degreeBound p : ℤ) by exact_mod_cast h)

def rowBlock (ell j : ℕ) := ell + 4 * (j+1)

private theorem row_base (ell j : ℕ) :
    (2 : ℤ)^ell * (frequency j : ℤ) = (2 : ℤ)^(rowBlock ell j) := by
  rw [rowBlock, pow_add, pow_mul]
  simp [frequency]

theorem row_contains {ell j : ℕ} {h : ℤ} (hn : 0 ≤ h) (hh : h < (2:ℤ)^ell) :
    InDyadicBlock (rowBlock ell j) ((2:ℤ)^ell * (frequency j : ℤ) + h) := by
  rw [row_base]
  have hle : (2 : ℤ)^ell ≤ 2^(rowBlock ell j) :=
    pow_le_pow_right₀ (by decide) (Nat.le_add_right _ _)
  constructor
  · omega
  · rw [pow_succ]
    omega

theorem extension_blocks {p : Spectrum} (ha : Analytic p) {ell : ℕ}
    (hs : (degreeBound p : ℤ) < (2:ℤ)^ell) (r k : ℕ) :
    spectrumBlockSum (p * dilate ((2:ℤ)^ell) (lacunaryAnalytic r)) k =
      ∑ j ∈ Finset.range r, if k = rowBlock ell j then spectrumMass p * amplitude r j else 0 := by
  classical
  simp only [lacunaryAnalytic, map_sum, dilate_single, Finset.mul_sum, blockSum_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hmem (h : ℤ) (hh : h ∈ p.coeff.support) :
      InDyadicBlock (rowBlock ell j) ((2:ℤ)^ell * (frequency j : ℤ) + h) :=
    row_contains (ha h hh) ((le_abs_self h).trans (within_degreeBound p h hh) |>.trans_lt hs)
  split_ifs with he
  · subst k
    exact blockSum_shift_full _ hmem
  · exact blockSum_shift_empty _ fun h hh hk => he (block_unique hk (hmem h hh))

theorem extension_blocks_le {p : Spectrum} (ha : Analytic p) (hp : Laurent.CoeffNonneg p)
    {ell : ℕ} (hs : (degreeBound p : ℤ) < (2:ℤ)^ell) (r k : ℕ) :
    spectrumBlockSum (p * dilate ((2:ℤ)^ell) (lacunaryAnalytic r)) k ≤
      spectrumMass p / Real.sqrt (harmonicMass r) := by
  classical
  have hm : 0 ≤ spectrumMass p := Finset.sum_nonneg fun i _ => hp i
  rw [extension_blocks ha hs]
  by_cases h : ∃ j ∈ Finset.range r, k = rowBlock ell j
  · obtain ⟨j,hj,rfl⟩ := h
    rw [Finset.sum_eq_single j, if_pos rfl, div_eq_mul_inv]
    · apply mul_le_mul_of_nonneg_left _ hm
      unfold amplitude
      have hj' : (1 : ℝ) ≤ Real.sqrt ((j:ℝ)+1) := by
        exact Real.le_sqrt_of_sq_le (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) j])
      exact mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ hj')
    · intro i _ hi
      apply ite_eq_right
      unfold rowBlock
      omega
    · exact fun hn => False.elim (hn hj)
  · rw [Finset.sum_eq_zero (fun j hj => ite_eq_right (fun e => h ⟨j,hj,e⟩))]
    positivity

/-- The two norm conditions are for Lebesgue probability measure on the actual circle. -/
structure SmallFactor (B : Spectrum) (T η : ℝ) : Prop where
  nonnegative : Laurent.CoeffNonneg B
  positiveSupport : ∀ n ∈ B.coeff.support, 0 < n
  unitEnergy : (∫ x, ‖Laurent.eval B x‖^2 ∂haar) = 1
  fourth : T ≤ ∫ x, ‖Laurent.eval B x‖^4 ∂haar
  squareBlocks : ∀ k, spectrumBlockSum (Laurent.autocorrelation B) k ≤ 1
  analyticBlocks : ∀ k, spectrumBlockSum B k ≤ η

theorem exists_smallFactor (T : ℝ) {η : ℝ} (hη : 0 < η) : ∃ B, SmallFactor B T η := by
  obtain ⟨t, ht⟩ := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 7/4)).eventually_ge_atTop T |>.exists
  let A := stage t
  let P := density t
  let d := max (degreeBound A) (radius t)
  let ell := d + 4
  let l : ℤ := 2^ell
  have hL : 8*((d:ℤ)+1) < l := by
    have h : (d:ℤ) < 2^d := by exact_mod_cast (Nat.lt_two_pow_self (n := d))
    dsimp [l,ell]
    rw [pow_add]
    norm_num
    omega
  have hr : (radius t : ℤ) ≤ d := by exact_mod_cast (le_max_right (degreeBound A) (radius t))
  have ha : (degreeBound A : ℤ) ≤ d := by exact_mod_cast (le_max_left (degreeBound A) (radius t))
  let H := max 4 (max (2*spectrumMass P) ((spectrumMass A/η)^2))
  obtain ⟨r,hr2,hR⟩ := exists_size H
  have hr0 : 0 < r := by omega
  have h4 : 4 ≤ harmonicMass r := (le_max_left _ _).trans hR
  have hH : 0 < harmonicMass r := by linarith
  have hmass : 2*spectrumMass P ≤ harmonicMass r := (le_max_left _ _).trans ((le_max_right _ _).trans hR)
  have hsqrt : spectrumMass A/η ≤ Real.sqrt (harmonicMass r) :=
    Real.le_sqrt_of_sq_le ((le_max_right _ _).trans ((le_max_right _ _).trans hR))
  let B := A * dilate l (lacunaryAnalytic r)
  have hsq : Laurent.autocorrelation B = P * dilate l (lacunarySquare r) := by
    change Laurent.autocorrelation (A * dilate l (lacunaryAnalytic r)) = _
    rw [autocorrelation_mul_dilate]
    exact congrArg (fun a => a * dilate l (lacunarySquare r)) (stage_square t)
  have hp0 : P.coeff 0 = 1 := by
    dsimp [P]
    rw [density_eq_product]
    exact StageMoments.coeff_zero_stageProduct separation factors.normalized _
  have hq0 := coeff_zero_lacunarySquare hr0
  refine ⟨B, extension_nonnegative (stage_nonnegative _) _ _,
    extension_positive (stage_analytic _) (by dsimp [l]; positivity) _, ?_, ?_, ?_, ?_⟩
  · rw [square_integral, hsq, constant_mul_dilate _ (within_density t) (by positivity) (by omega), hp0, hq0, one_mul]
  · rw [fourth_integral, hsq, mul_pow, ← map_pow,
      constant_mul_dilate _ (StageMoments.within_pow (within_density t) 2) (by positivity) (by omega)]
    have he := density_sq_growth t
    have hpos : 0 ≤ (P^2).coeff 0 := (by positivity : (0:ℝ) ≤ (7/4)^t).trans he
    have hq := square_second_ge_seven_fourths hr0 h4
    exact (ht.trans he).trans (le_mul_of_one_le_right hpos (by linarith))
  · intro k
    rw [hsq]
    refine (spectrumBlockSum_squareProduct_le (coeff_nonneg_density t) (within_density t)
      (ell := ell) (by change 8*((radius t : ℤ)+1) < l; omega) hr0 k).trans (max_le ?_ ?_)
    · simpa only [stage_square] using stage_blocks t k
    · rw [← mul_div_assoc, div_le_iff₀ hH, one_mul]
      linarith
  · intro k
    refine (extension_blocks_le (stage_analytic t) (stage_nonnegative t) (ell := ell)
      (by change (degreeBound A : ℤ) < l; omega) r k).trans ?_
    rw [div_le_iff₀ (Real.sqrt_pos.2 hH)]
    have := (div_le_iff₀ hη).mp hsqrt
    linarith

end Holland.Counterexample.AnalyticFactor
