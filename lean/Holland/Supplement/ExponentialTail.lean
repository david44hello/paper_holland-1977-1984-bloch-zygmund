-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Holland.Supplement.ExponentialLaw
public import Holland.Supplement.ShiftedBlocks
public import Holland.Supplement.QuadraticTail
public import Holland.Counterexample.SignedZygmund
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-! # Normalized convolution and block decay for exponential localization
The split at half the dyadic scale retains the printed far-tail estimate. -/

@[expose] public noncomputable section
namespace Holland.Supplement.ExponentialWindow

open Holland.Counterexample MeasureTheory Set Filter
open scoped Topology Real ENNReal

private theorem norm_eq_re {μ : Measure Torus} (h : NonnegCoefficients μ) (n : ℤ) :
    ‖fsCoeff μ n‖ = (fsCoeff μ n).re := by
  have he : fsCoeff μ n = ((fsCoeff μ n).re : ℂ) := Complex.ext rfl (h n).1
  conv_lhs => rw [he]
  exact Complex.norm_of_nonneg (h n).2

/-- Normalized mass at shift l before summing over the integer frequency shifts. -/
def blockTerm (d : ℝ) (k : ℕ) (l : ℤ) :=
  (normalizer d)⁻¹ * (coeff d l * ShiftedBlocks.translated Construction.μ k l)

theorem blockTerm_nonneg {d : ℝ} (hd : 0 < d) (hd' : d < 1/2) (k : ℕ) (l : ℤ) :
    0 ≤ blockTerm d k l := by
  exact mul_nonneg (inv_pos.mpr (normalizer_pos hd hd')).le (mul_nonneg (coeff_pos hd hd' l).le
    (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))

theorem hasSum_block {d : ℝ} (hd : 0 < d) (hd' : d < 1/2) (k : ℕ) :
    HasSum (blockTerm d k) (blockSum (localized d) k) := by
  have h := hasSum_sum (s := dyadicBlock k) (fun n _ ↦ hasSum_localized_re hd hd' (n:ℤ))
  simp only [blockSum,norm_eq_re (localized_nonnegCoefficients hd hd')]
  apply h.congr_fun
  intro l
  simp only [blockTerm,ShiftedBlocks.translated,norm_eq_re Construction.nonnegative_coefficients,
    Finset.mul_sum]

def nearContribution (d : ℝ) (k : ℕ) :=
  ∑' l : ℤ, if |l| ≤ (2:ℤ)^k then blockTerm d (k+1) l else 0

def farContribution (d : ℝ) (k : ℕ) :=
  ∑' l, QuadraticTail.far (blockTerm d (k+1)) (2^k) l

theorem block_split {d : ℝ} (hd : 0 < d) (hd' : d < 1/2) (k : ℕ) :
    blockSum (localized d) (k+1) = nearContribution d k + farContribution d k := by
  let f := blockTerm d (k+1)
  have h := hasSum_block hd hd' (k+1)
  have hf := blockTerm_nonneg hd hd' (k+1)
  have hnear : Summable (fun l : ℤ ↦ if |l| ≤ (2:ℤ)^k then f l else 0) :=
    Summable.of_nonneg_of_le (fun l ↦ by split <;> simp [f,hf]) (fun l ↦ by split <;> simp [f,hf]) h.summable
  have hfar := QuadraticTail.far_summable h.summable hf (2^k)
  rw [← h.tsum_eq,nearContribution,farContribution,← hnear.tsum_add hfar]
  apply tsum_congr
  intro l
  by_cases hl : |l| ≤ (2:ℤ)^k <;> simp [QuadraticTail.far,hl,lt_iff_not_ge,f]

theorem near_estimate {d : ℝ} (hd : 0 < d) (hd' : d < 1/2) (k : ℕ) :
    nearContribution d k ≤ (normalizer d)⁻¹ * ((∑' l, coeff d l) *
      (blockSum Construction.μ k + blockSum Construction.μ (k+1) + blockSum Construction.μ (k+2))) := by
  let A := blockSum Construction.μ k + blockSum Construction.μ (k+1) + blockSum Construction.μ (k+2)
  have hA : 0 ≤ A := add_nonneg (add_nonneg (blockSum_nonneg _ _) (blockSum_nonneg _ _)) (blockSum_nonneg _ _)
  have hZ := (inv_pos.mpr (normalizer_pos hd hd')).le
  let g (l : ℤ) := if |l| ≤ (2:ℤ)^k then blockTerm d (k+1) l else 0
  have hg : Summable g := Summable.of_nonneg_of_le
    (fun l ↦ by dsimp [g]; split <;> simp [blockTerm_nonneg hd hd'])
    (fun l ↦ by dsimp [g]; split <;> simp [blockTerm_nonneg hd hd']) (hasSum_block hd hd' (k+1)).summable
  have hb (l : ℤ) : g l ≤ (normalizer d)⁻¹ * (coeff d l * A) := by
    by_cases hl : |l| ≤ (2:ℤ)^k
    · simp only [g,if_pos hl,blockTerm]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (ShiftedBlocks.near _ k hl)
        (coeff_pos hd hd' l).le) hZ
    · simp only [g,if_neg hl]
      exact mul_nonneg hZ (mul_nonneg (coeff_pos hd hd' l).le hA)
  exact (hg.tsum_le_tsum hb (((summable_coeff hd hd').mul_right A).mul_left _)).trans_eq
    (by rw [tsum_mul_left,tsum_mul_right])

theorem far_estimate {d : ℝ} (hd : 0 < d) (hd' : d < 1/2) {M : ℝ}
    (hM : ∀ j, blockSum Construction.μ j ≤ M) (k : ℕ) :
    farContribution d k ≤ (normalizer d)⁻¹ * (2*decayConstant d/(2:ℝ)^k *
      (1+(2*((k:ℝ)+1)+2)*M)) := by
  let B := 1+(2*((k:ℝ)+1)+2)*M
  have hM' := (blockSum_nonneg _ 0).trans (hM 0)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hZ := (inv_pos.mpr (normalizer_pos hd hd')).le
  let w := QuadraticTail.far (coeff d) (2^k)
  let v := QuadraticTail.far (blockTerm d (k+1)) (2^k)
  have hw : Summable w := QuadraticTail.far_summable (summable_coeff hd hd') (fun n ↦ (coeff_pos hd hd' n).le) _
  have hv : Summable v := QuadraticTail.far_summable (hasSum_block hd hd' _).summable
    (blockTerm_nonneg hd hd' _) _
  have hle (l : ℤ) : v l ≤ (normalizer d)⁻¹ * (w l * B) := by
    by_cases h : ((2^k : ℕ):ℤ) < |l|
    · simp only [v,w,QuadraticTail.far,if_pos h,blockTerm]
      have hu := ShiftedBlocks.uniform _ hM (k+1) l
      push_cast at hu
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu (coeff_pos hd hd' l).le) hZ
    · simp only [v,w,QuadraticTail.far,ite_eq_right h,zero_mul,mul_zero,le_refl]
  have htail : ∑' l, w l ≤ 2 * decayConstant d / (2:ℝ)^k := by
    simpa [w] using QuadraticTail.bound (summable_coeff hd hd') (fun l ↦ (coeff_pos hd hd' l).le)
      (by dsimp [decayConstant]; positivity) (fun l ↦ (coeff_bounds hd hd' l).2)
      (H := 2^k) (by positivity)
  have hs := hv.tsum_le_tsum hle ((hw.mul_right B).mul_left _)
  rw [tsum_mul_left,tsum_mul_right] at hs
  exact hs.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right htail hB) hZ)

theorem block_decay {d : ℝ} (hd : 0 < d) (hd' : d < 1/2) :
    Tendsto (blockSum (localized d)) atTop (𝓝 0) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  have ht := Construction.tendsto_blockSum_zero
  have h₁ := (tendsto_add_atTop_iff_nat 1).mpr ht
  have h₂ := (tendsto_add_atTop_iff_nat 2).mpr ht
  let C := decayConstant d
  let Z := (normalizer d)⁻¹
  let h := ∑' l, coeff d l
  have ha : Tendsto (fun k ↦ Z*(h*(blockSum Construction.μ k + blockSum Construction.μ (k+1) +
      blockSum Construction.μ (k+2)))) atTop (𝓝 0) := by
    simpa using (((ht.add h₁).add h₂).const_mul h).const_mul Z
  have hp₀ : Tendsto (fun k : ℕ ↦ 1/(2:ℝ)^k) atTop (𝓝 0) := by
    simpa using tendsto_pow_const_div_const_pow_of_one_lt 0 (by norm_num : (1:ℝ)<2)
  have hp₁ : Tendsto (fun k : ℕ ↦ (k:ℝ)/(2:ℝ)^k) atTop (𝓝 0) := by
    simpa using tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1:ℝ)<2)
  have hb : Tendsto (fun k : ℕ ↦ Z*(2*C/(2:ℝ)^k*(1+(2*((k:ℝ)+1)+2)*1))) atTop (𝓝 0) := by
    have he := (hp₀.const_mul (10*Z*C)).add (hp₁.const_mul (4*Z*C))
    convert he using 1 <;> first | (ext k; ring) | ring
  apply squeeze_zero (fun k ↦ blockSum_nonneg _ _) _ (by simpa using ha.add hb)
  intro k
  rw [block_split hd hd' k]
  exact add_le_add (near_estimate hd hd' k) (by simpa only [mul_one] using far_estimate hd hd' Construction.blockSum_le_one k)

theorem localized_littleZygmund {d : ℝ} (hd : 0 < d) (hd' : d < 1/2) :
    LittleZygmund (localized d) := by
  let μ := localized d
  letI : IsProbabilityMeasure μ := localized_probability hd hd'
  let J : JordanDecomposition Torus := {posPart := μ, negPart := 0, mutuallySingular := by simp}
  let s := J.toSignedMeasure
  have hj : s.toJordanDecomposition = J := J.toJordanDecomposition_toSignedMeasure
  have hc (n : ℤ) : SignedDyadic.coeff s n = fsCoeff μ n := by
    simp [SignedDyadic.coeff,SignedDyadic.pos,SignedDyadic.neg,hj,J,fsCoeff]
  have hs : SignedDyadic.Nonnegative s := by
    intro n
    rw [hc]
    exact localized_nonnegCoefficients hd hd' n
  have he : SignedDyadic.blocks s = blockSum μ := by
    ext k
    simp only [SignedDyadic.blocks,hc,blockSum]
  have hl := (SignedDyadic.littleZygmund_iff s hs).mpr (he ▸ block_decay hd hd')
  have hp : SignedDyadic.radianPrimitive s = primitive μ := by
    funext θ
    have hm : MeasurableSet (primitiveArc (periodFraction θ)) :=
      (isCompact_Icc.image (AddCircle.continuous_mk' 1)).measurableSet
    simp only [SignedDyadic.radianPrimitive,s,J,JordanDecomposition.toSignedMeasure,
      Measure.toSignedMeasure_zero,sub_zero,Measure.toSignedMeasure_apply_measurable hm,
      Measure.toSignedMeasure_apply_measurable MeasurableSet.univ]
    rfl
  exact ⟨localized_atomless d,by simpa only [hp] using hl.2⟩

/-- Corollary 3.1 for the measure obtained from the printed truncated exponential. -/
theorem exponential_localization {δ : ℝ} (hδ : 0 < δ) (hπ : δ < π) :
    let d := δ/(2*π)
    IsProbabilityMeasure (localized d) ∧ EvenMeasure (localized d) ∧
    (localized d).MutuallySingular haar ∧ NullSingletonClass (localized d) ∧
    (localized d).support = Localization.arc d ∧ NonnegCoefficients (localized d) ∧
    (∀ n, 0 < (fsCoeff (localized d) n).re) ∧ LittleZygmund (localized d) ∧
    ¬ Summable (fun n : ℤ ↦ ‖fsCoeff (localized d) n‖^2) := by
  let d := δ/(2*π)
  have hd : 0 < d := by dsimp [d]; positivity
  have hd' : d < 1/2 := (div_lt_iff₀ (by positivity : 0 < 2*π)).mpr (by linarith)
  refine ⟨localized_probability hd hd',localized_even hd,localized_singular d,localized_atomless d,
    localized_support hd hd',localized_nonnegCoefficients hd hd',localized_coeff_pos hd hd',
    localized_littleZygmund hd hd',?_⟩
  intro hs
  exact not_summable_localized_sq hd hd' (hs.comp_injective
    (show Function.Injective (fun j : ℕ ↦ ((j+1:ℕ):ℤ)) by intro i j e; dsimp at e; omega))

end Holland.Supplement.ExponentialWindow
