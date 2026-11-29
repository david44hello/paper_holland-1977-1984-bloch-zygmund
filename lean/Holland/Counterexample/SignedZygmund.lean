-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Holland.Counterexample.SignedFejer
import Mathlib.Tactic

/-! # Lemma 2.1(a) for finite real signed Borel measures on the period-one circle

The closed-arc primitive uses radian arguments. The Fejér necessity estimate
uses a single step at each block and yields 2π² in the reverse inequality.
-/

@[expose] public noncomputable section
namespace Holland.Counterexample.SignedDyadic

open MeasureTheory Filter Set
open scoped Real Topology

theorem secondDifference_le (s : Signed) (hc : Nonnegative s) {B : ℝ} (hb : ∀ k, blocks s k ≤ B)
    (θ h : ℝ) (hh : 0 < h) :
    |secondDifference (radianPrimitive s) θ h| ≤ (12/π)*B*h := by
  rw [← delta_phase]
  calc
    _ ≤ (3/π)*h*∑' k, blocks s k * dyadicKernel (3*h/4) k := delta_bound s hb hc h hh _
    _ ≤ (3/π)*h*(4*B) :=
      mul_le_mul_of_nonneg_left (weightedKernel_le (by positivity) (blocks_nonneg s) hb) (by positivity)
    _ = _ := by ring

theorem zygmund_iff (s : Signed) (hc : Nonnegative s) :
    Zygmund s ↔ BddAbove (range (blocks s)) := by
  constructor
  · rintro ⟨hs,C,hC⟩
    refine ⟨2*π^2*C,?_⟩
    rintro _ ⟨k,rfl⟩
    exact block_at_testStep s hs hc k (fun θ => hC θ _ (testStep_pos k))
  · rintro ⟨B,hB⟩
    have hb (k : ℕ) := hB (mem_range_self k)
    exact ⟨atomless_of_block_bound s hb,(12/π)*B,secondDifference_le s hc hb⟩

theorem littleZygmund_iff (s : Signed) (hc : Nonnegative s) :
    LittleZygmund s ↔ Tendsto (blocks s) atTop (𝓝 0) := by
  constructor
  · rintro ⟨hs,H⟩
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨δ,hδ,h⟩ := H (ε/(4*π^2)) (by positivity)
    filter_upwards [testStep_tendsto.eventually_lt_const hδ] with k hk
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (blocks_nonneg s k)]
    calc
      blocks s k ≤ 2*π^2*(ε/(4*π^2)) :=
        block_at_testStep s hs hc k (fun θ => h θ _ (testStep_pos k) hk)
      _ = ε/2 := by field_simp [Real.pi_ne_zero]; ring
      _ < ε := by linarith
  · intro ht
    obtain ⟨B,hB⟩ := ht.bddAbove_range
    have hb (k : ℕ) := hB (mem_range_self k)
    refine ⟨atomless_of_block_bound s hb,?_⟩
    intro ε hε
    obtain ⟨δ,hδ,hsmall⟩ := weightedKernel_small (blocks_nonneg s) hb ht
      (show 0 < ε*π/3 by positivity)
    refine ⟨δ,hδ,?_⟩
    intro θ h hh hlt
    rw [← delta_phase]
    calc
      _ ≤ (3/π)*h*∑' k, blocks s k * dyadicKernel (3*h/4) k := delta_bound s hb hc h hh _
      _ ≤ (3/π)*h*(ε*π/3) :=
        mul_le_mul_of_nonneg_left (hsmall (3*h/4) (by positivity) (by linarith)).le (by positivity)
      _ = _ := by field_simp [Real.pi_ne_zero] <;> ring

def blockSup (s : Signed) := sSup (range (blocks s))

def quotients (s : Signed) : Set ℝ :=
  range (fun q : ℝ × Ioi (0:ℝ) =>
    |secondDifference (radianPrimitive s) q.1 q.2.val| / q.2.val)

def seminorm (s : Signed) := sSup (quotients s)

private theorem quotients_nonempty (s : Signed) : (quotients s).Nonempty :=
  ⟨_,⟨(0,⟨1,zero_lt_one⟩),rfl⟩⟩

/-- Quantitative form with a sharper reverse constant from the modulated Fejér kernel. -/
theorem seminorm_bounds_sharp (s : Signed) (hc : Nonnegative s) (hb : BddAbove (range (blocks s))) :
    seminorm s ≤ (12/π)*blockSup s ∧ blockSup s ≤ 2*π^2*seminorm s := by
  have hM (k : ℕ) : blocks s k ≤ blockSup s := le_csSup hb (mem_range_self k)
  have hbound : (12/π)*blockSup s ∈ upperBounds (quotients s) := by
    rintro _ ⟨⟨θ,h,hh⟩,rfl⟩
    exact (div_le_iff₀ hh).mpr (secondDifference_le s hc hM θ h hh)
  refine ⟨csSup_le (quotients_nonempty s) hbound, csSup_le (range_nonempty _) ?_⟩
  rintro _ ⟨k,rfl⟩
  apply block_at_testStep s (atomless_of_block_bound s hM) hc k
  intro θ
  apply (div_le_iff₀ (testStep_pos k)).mp
  exact le_csSup ⟨_,hbound⟩ ⟨(θ,⟨_,testStep_pos k⟩),rfl⟩

/-- The printed constants of Lemma 2.1(a). -/
theorem seminorm_bounds (s : Signed) (hc : Nonnegative s) (hb : BddAbove (range (blocks s))) :
    seminorm s ≤ (12/π)*blockSup s ∧ blockSup s ≤ (20*π^2*Real.exp 1)*seminorm s := by
  obtain ⟨h₁,h₂⟩ := seminorm_bounds_sharp s hc hb
  have hM : 0 ≤ blockSup s := (blocks_nonneg s 0).trans (le_csSup hb (mem_range_self 0))
  have hS : 0 ≤ seminorm s := nonneg_of_mul_nonneg_right (hM.trans h₂) (by positivity : 0 < 2*π^2)
  refine ⟨h₁,h₂.trans (mul_le_mul_of_nonneg_right ?_ hS)⟩
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  nlinarith [mul_nonneg (sq_nonneg π) (sub_nonneg.mpr he),sq_nonneg π]

end Holland.Counterexample.SignedDyadic
