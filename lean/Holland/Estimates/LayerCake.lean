-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Holland.Estimates.LevelCount
public import Holland.Estimates.FourierPolynomial
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic

/-! # Finite layer cake for the sharp summation constants -/

@[expose] public noncomputable section
namespace Holland.Estimates
open MeasureTheory Set Filter Holland.Paper
open scoped Classical

def countAbove (x : ℕ → ℝ) (s : Finset ℕ) (t : ℝ) : ℝ :=
  ((s.filter (fun i => t ≤ x i)).card : ℝ)

private theorem layer_integrand (x : ℕ → ℝ) (s : Finset ℕ) (f : ℝ → ℝ) (t : ℝ) :
    (∑ i ∈ s, (Set.Iic (x i)).indicator f t) = countAbove x s t * f t := by
  simp only [Set.indicator_apply,Set.mem_Iic,countAbove,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]

theorem interval_layer_on (x : ℕ → ℝ) (s : Finset ℕ) (a u : ℝ) (f : ℝ → ℝ)
    (hu : ∀ i ∈ s, x i ∈ Icc a u) (hf : IntervalIntegrable f volume a u) :
    ∑ i ∈ s, (∫ t in a..x i, f t) = ∫ t in a..u, countAbove x s t * f t := by
  let F (i : ℕ) := (Set.Iic (x i)).indicator f
  have hI (i : ℕ) : IntervalIntegrable (F i) volume a u :=
    intervalIntegrable_iff.mpr ((intervalIntegrable_iff.mp hf).indicator measurableSet_Iic)
  calc
    _ = ∑ i ∈ s, (∫ t in a..u, F i t) := Finset.sum_congr rfl fun i hi =>
      (intervalIntegral.integral_indicator (f := f) (hu i hi)).symm
    _ = ∫ t in a..u, ∑ i ∈ s, F i t :=
      (intervalIntegral.integral_finsetSum (fun i _ => hI i)).symm
    _ = _ := intervalIntegral.integral_congr fun t _ => layer_integrand x s f t

theorem interval_layer (x : ℕ → ℝ) (s : Finset ℕ) (u : ℝ) (f : ℝ → ℝ)
    (hu : ∀ i ∈ s, x i ∈ Icc 0 u) (hf : IntervalIntegrable f volume 0 u) :
    ∑ i ∈ s, (∫ t in 0..x i, f t) = ∫ t in 0..u, countAbove x s t * f t :=
  interval_layer_on x s 0 u f hu hf

theorem layer_integrable (x : ℕ → ℝ) (s : Finset ℕ) (u : ℝ) (f : ℝ → ℝ) {a : ℝ}
    (hf : IntervalIntegrable f volume a u) :
    IntervalIntegrable (fun t => countAbove x s t * f t) volume a u := by
  simp_rw [← layer_integrand]
  apply intervalIntegrable_iff.mpr
  apply integrable_finsetSum
  intro i _
  exact (intervalIntegrable_iff.mp hf).indicator measurableSet_Iic

theorem power_primitive (x q : ℝ) (hq : 0 < q) :
    ∫ t in 0..x, q*t^(q-1) = x^q := by
  rw [intervalIntegral.integral_const_mul,integral_rpow (Or.inl (by linarith : -1 < q-1))]
  rw [sub_add_cancel,Real.zero_rpow hq.ne',sub_zero]
  field_simp

theorem power_layer_bound (x : ℕ → ℝ) (u C q : ℝ) (hu : 0 ≤ u) (hq : 2 < q)
    (hx : ∀ i, x i ∈ Icc 0 u)
    (hcount : ∀ s : Finset ℕ, ∀ t : ℝ, 0 < t → countAbove x s t ≤ C/t^2) :
    Summable (fun i => (x i)^q) ∧ ∑' i, (x i)^q ≤ C*q/(q-2)*u^(q-2) := by
  let f (t : ℝ) := q*t^(q-1)
  let g (t : ℝ) := C*q*t^(q-3)
  have hf : IntervalIntegrable f volume 0 u :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < q-1)).const_mul q
  have hg : IntervalIntegrable g volume 0 u :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < q-3)).const_mul (C*q)
  have bound (s : Finset ℕ) : (∑ i ∈ s, (x i)^q) ≤ C*q/(q-2)*u^(q-2) := by
    calc
      _ = ∑ i ∈ s, (∫ t in 0..x i, f t) := Finset.sum_congr rfl fun i _ =>
        (power_primitive (x i) q (by linarith)).symm
      _ = ∫ t in 0..u, countAbove x s t * f t := interval_layer x s u f (fun i _ => hx i) hf
      _ ≤ ∫ t in 0..u, g t := by
        apply intervalIntegral.integral_mono_on_of_le_Ioo hu (layer_integrable x s u f hf) hg
        intro t ht
        have ht' := ht.1
        have eq : t^(q-1) = t^(q-3)*t^2 := by
          rw [show q-1 = (q-3)+(2:ℝ) by ring,Real.rpow_add ht']
          norm_cast
        have le := mul_le_mul_of_nonneg_right (hcount s t ht') (show 0 ≤ f t by dsimp [f]; positivity)
        exact le.trans_eq (by dsimp [f,g]; rw [eq]; field_simp <;> ring)
      _ = _ := by
        dsimp [g]
        rw [intervalIntegral.integral_const_mul,integral_rpow (Or.inl (by linarith : -1 < q-3))]
        rw [show q-3+1 = q-2 by ring,Real.zero_rpow (by linarith : q-2 ≠ 0),sub_zero]
        ring
  have pos : 0 ≤ fun i => (x i)^q := fun i => Real.rpow_nonneg (hx i).1 q
  exact ⟨summable_of_sum_le pos bound,Real.tsum_le_of_sum_le pos bound⟩

theorem succ_mem_block (i : ℕ) : i+1 ∈ dyadicBlock (Nat.log 2 (i+1)) :=
  Finset.mem_Ico.mpr ⟨Nat.pow_log_le_self _ (by omega),Nat.lt_pow_succ_log_self (by decide) _⟩

theorem positiveCoeff_le_blockSup (μ : Measure Torus) (hb : BddAbove (Set.range (blockSum μ))) (i : ℕ) :
    positiveCoeff μ i ≤ blockSup μ := by
  have h := Finset.single_le_sum (f := fun n : ℕ => ‖fsCoeff μ n‖)
    (fun n _ => norm_nonneg _) (succ_mem_block i)
  exact h.trans (le_csSup hb (Set.mem_range_self (Nat.log 2 (i+1))))

theorem finite_count_of_local (μ : Measure Torus) [IsProbabilityMeasure μ] (w : ℝ) (hw : 0 < w)
    (localBound : LocalWeak) (hcol : ∀ k, collarSum μ k ≤ w) (s : Finset ℕ) (t : ℝ) (ht : 0 < t) :
    countAbove (positiveCoeff μ) s t ≤ 56*w/t^2 := by
  let A := s.filter (fun i => t ≤ positiveCoeff μ i)
  obtain ⟨hf, hbound, _⟩ := localBound μ inferInstance Set.univ w t hw ht (fun k _ => hcol k)
  have hcard : A.card ≤ hf.toFinset.card := by
    apply Finset.card_le_card_of_injOn Nat.succ
    · intro i hi
      apply hf.mem_toFinset.mpr
      exact ⟨⟨_,Set.mem_univ _,succ_mem_block i⟩,(Finset.mem_filter.mp hi).2⟩
    · exact Nat.succ_injective.injOn
  change (A.card:ℝ) ≤ _
  rw [Set.ncard_eq_toFinset_card _ hf] at hbound
  exact (Nat.cast_le.mpr hcard).trans hbound

theorem global_power_of_local (hlocal : LocalWeak) (μ : Measure Torus) [IsProbabilityMeasure μ]
    (hb : BddAbove (Set.range (blockSum μ))) (q : ℝ) (hq : 2 < q) :
    Summable (fun i => positiveCoeff μ i ^ q) ∧
      ∑' i, positiveCoeff μ i ^ q ≤ 56*q/(q-2)*blockSup μ*(min 1 (blockSup μ))^(q-2) := by
  let M := blockSup μ
  have hM (k : ℕ) : blockSum μ k ≤ M := le_csSup hb (Set.mem_range_self k)
  have hm : 0 ≤ M := (blockSum_nonneg μ 0).trans (hM 0)
  have hc (k : ℕ) : collarSum μ k ≤ M := by
    unfold collarSum
    apply max_le
    · split_ifs <;> first | exact hm | exact hM _
    · exact max_le (hM _) (hM _)
  have hx (i : ℕ) : positiveCoeff μ i ∈ Icc 0 (min 1 M) :=
    ⟨norm_nonneg _,le_min (norm_fsCoeff_le_one μ _) (positiveCoeff_le_blockSup μ hb i)⟩
  rcases hm.eq_or_lt with hz | hp
  · have he (i : ℕ) : positiveCoeff μ i = 0 := le_antisymm ((hx i).2.trans (min_le_right ..) |>.trans_eq hz.symm) (hx i).1
    change Summable _ ∧ _ ≤ 56*q/(q-2)*M*(min 1 M)^(q-2)
    simp [he,hz.symm,Real.zero_rpow (by linarith : q ≠ 0)]
  · obtain ⟨hs, h⟩ := power_layer_bound (positiveCoeff μ) (min 1 M) (56*M) q (le_min (by norm_num) hm) hq hx
      (finite_count_of_local μ M hp hlocal hc)
    exact ⟨hs,h.trans_eq (by dsimp [M]; ring)⟩

end Holland.Estimates
