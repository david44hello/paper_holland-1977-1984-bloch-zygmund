-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Holland.Counterexample.Primitive
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
import all Holland.Counterexample.BlockLimit
import all Holland.Counterexample.Primitive
import Mathlib.NumberTheory.ZetaValues
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! # Fourier coefficients of the closed-arc primitive of a finite signed measure

On the fundamental interval the centered arc indicator is a constant in the
upper endpoint minus a translated first Bernoulli polynomial. Fubini thus
computes the Fourier coefficients for the actual signed arc mass.
-/

@[expose] public noncomputable section
namespace Holland.Counterexample.SignedDyadic

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate

abbrev Signed := SignedMeasure Torus
abbrev pos (s : Signed) := s.toJordanDecomposition.posPart
abbrev neg (s : Signed) := s.toJordanDecomposition.negPart
abbrev m : Measure Torus := AddCircle.haarAddCircle

def coeff (s : Signed) (n : ℤ) : ℂ := fsCoeff (pos s) n - fsCoeff (neg s) n
def Nonnegative (s : Signed) := ∀ n, (coeff s n).im = 0 ∧ 0 ≤ (coeff s n).re
def blocks (s : Signed) (k : ℕ) := ∑ n ∈ dyadicBlock k, ‖coeff s n‖
def Atomless (s : Signed) := ∀ x : Torus, s {x} = 0

def rep (x : Torus) : ℝ := AddCircle.equivIco 1 0 x
def phase (θ : ℝ) : Torus := (θ/(2*π) : ℝ)
def W (s : Signed) (x : Torus) : ℝ := s (primitiveArc (rep x)) - s univ * rep x
def radianPrimitive (s : Signed) (θ : ℝ) := s (primitiveArc (periodFraction θ)) - s univ * periodFraction θ

def Zygmund (s : Signed) := Atomless s ∧ ∃ C : ℝ, ∀ θ h, 0 < h →
  |secondDifference (radianPrimitive s) θ h| ≤ C*h
def LittleZygmund (s : Signed) := Atomless s ∧ ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
  ∀ θ h, 0 < h → h < δ → |secondDifference (radianPrimitive s) θ h| ≤ ε*h

theorem blocks_nonneg (s : Signed) (k : ℕ) : 0 ≤ blocks s k := Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem coeff_neg (s : Signed) (n : ℤ) : coeff s (-n) = conj (coeff s n) := by
  simp only [coeff, Estimates.fsCoeff_neg, map_sub]

theorem rep_bounds (x : Torus) : 0 ≤ rep x ∧ rep x < 1 := by
  simpa only [rep, Set.mem_Ico, zero_add] using (AddCircle.equivIco 1 0 x).property

theorem coe_rep (x : Torus) : ((rep x : ℝ) : Torus) = x := AddCircle.coe_equivIco

theorem rep_coe (x : ℝ) : rep (x : Torus) = Int.fract x := by
  rw [← AddCircle.coe_fract x]
  exact AddCircle.equivIco_coe_of_mem ⟨Int.fract_nonneg _, by simpa using Int.fract_lt_one x⟩

theorem rep_phase (θ : ℝ) : rep (phase θ) = periodFraction θ := rep_coe _
theorem primitive_eq (s : Signed) (θ : ℝ) : radianPrimitive s θ = W s (phase θ) := by
  rw [W,rep_phase]; rfl

theorem phase_angle (x : Torus) : phase (2*π*rep x) = x := by
  change (((2*π*rep x)/(2*π) : ℝ) : Torus) = x
  rw [show 2*π*rep x/(2*π) = rep x by field_simp, coe_rep]

theorem phase_add (θ h : ℝ) : phase (θ+h) = phase θ + phase h := by simp [phase,add_div,AddCircle.coe_add]
theorem phase_sub (θ h : ℝ) : phase (θ-h) = phase θ - phase h := by simp [phase,sub_div,AddCircle.coe_sub]

theorem char_add (n : ℤ) (x y : Torus) : fourier n (x+y) = fourier n x * fourier n y := by
  simp only [fourier_apply,smul_add,AddCircle.toCircle_add,Circle.coe_mul]

theorem char_neg_arg (n : ℤ) (x : Torus) : fourier n (-x) = fourier (-n) x := by
  simp only [fourier_apply,smul_neg,neg_smul]

theorem fourierCoeff_translate (f : Torus → ℂ) (y : Torus) (n : ℤ) :
    fourierCoeff (fun t => f (t+y)) n = fourier n y * fourierCoeff f n := by
  change (∫ t, fourier (-n) t * f (t+y) ∂m) = _
  rw [← integral_add_right_eq_self (μ := m) (fun t : Torus => fourier (-n) t * f (t+y)) (-y)]
  simp only [neg_add_cancel_right, add_neg_cancel_right, char_add, char_neg_arg, neg_neg]
  change (∫ t, fourier (-n) t * fourier n y * f t ∂m) = fourier n y * ∫ t, fourier (-n) t * f t ∂m
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun _ => by ring)

private theorem blockKernel_integral (ν : Measure Torus) [IsFiniteMeasure ν] (x : Torus) (k : ℕ) :
    (∫ y, blockKernel x k y ∂ν) = (∑ n ∈ dyadicBlock k, fourier (n:ℤ) x * fsCoeff ν n)/(2:ℂ)^k := by
  have ht (n : ℤ) (y : Torus) : fourier n (x-y) = fourier n x * fourier (-n) y := by
    rw [sub_eq_add_neg,char_add,char_neg_arg]
  simp only [blockKernel,integral_div,ht]
  rw [integral_finsetSum]
  · simp only [integral_const_mul,fsCoeff]
  · intro n _
    exact ((fourier (-(n:ℤ))).continuous.const_mul (fourier (n:ℤ) x)).integrable_of_hasCompactSupport
      (.of_compactSpace _)

private theorem kernel_mass (ν : Measure Torus) [IsFiniteMeasure ν] (x : Torus) :
    Tendsto (fun k => ∫ y, blockKernel x k y ∂ν) atTop (𝓝 ((ν.real {x} : ℝ) : ℂ)) := by
  have h := tendsto_integral_of_dominated_convergence (μ := ν) (F := blockKernel x)
    (f := ({x} : Set Torus).indicator (fun _ => (1:ℂ))) (fun _ => (1:ℝ))
    (fun k => (continuous_blockKernel x k).aestronglyMeasurable) (integrable_const _)
    (fun k => Eventually.of_forall fun y => norm_blockKernel_le x y k)
    (Eventually.of_forall (tendsto_blockKernel x))
  rw [integral_indicator_const _ (measurableSet_singleton x),Complex.real_smul,mul_one] at h
  exact h

theorem atomless_of_block_bound (s : Signed) {B : ℝ} (hb : ∀ k, blocks s k ≤ B) : Atomless s := by
  intro x
  let v (k : ℕ) := (∫ y, blockKernel x k y ∂pos s) - ∫ y, blockKernel x k y ∂neg s
  have hz : Tendsto v atTop (𝓝 0) := by
    apply squeeze_zero_norm _ (tendsto_div_two_pow B)
    intro k
    simp only [v, blockKernel_integral, ← sub_div, ← Finset.sum_sub_distrib, ← mul_sub,
      norm_div,norm_pow,Complex.norm_ofNat]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact (norm_sum_le _ _).trans (by simpa only [norm_mul,fourier_apply,Circle.norm_coe,one_mul,blocks,coeff] using hb k)
  have h := tendsto_nhds_unique ((kernel_mass (pos s) x).sub (kernel_mass (neg s) x)) hz
  rw [s.apply_eq_posPart_real_sub_negPart_real (measurableSet_singleton x)]
  exact Complex.ofReal_eq_zero.mp (by simpa only [Complex.ofReal_sub] using h)

private theorem parts_null (s : Signed) (hs : Atomless s) :
    NullSingletonClass (pos s) ∧ NullSingletonClass (neg s) := by
  have both (x : Torus) : pos s {x} = 0 ∧ neg s {x} = 0 := by
    have he := hs x
    rw [s.apply_eq_posPart_real_sub_negPart_real (measurableSet_singleton x), sub_eq_zero] at he
    obtain ⟨u,_,hp,hn⟩ := s.toJordanDecomposition.mutuallySingular
    by_cases hx : x ∈ u
    · have h := measure_mono_null (singleton_subset_iff.mpr hx) hp
      exact ⟨h, (measureReal_eq_zero_iff).mp (he.symm.trans ((measureReal_eq_zero_iff).mpr h))⟩
    · have h := measure_mono_null (singleton_subset_iff.mpr (show x ∈ uᶜ from hx)) hn
      exact ⟨(measureReal_eq_zero_iff).mp (he.trans ((measureReal_eq_zero_iff).mpr h)), h⟩
  exact ⟨⟨fun x => (both x).1⟩,⟨fun x => (both x).2⟩⟩

private def saw (x : Torus) : ℝ := rep x - 1/2
private theorem measurable_rep : Measurable rep :=
  measurable_subtype_coe.comp (AddCircle.measurableEquivIco 1 0).measurable
private theorem measurable_saw : Measurable saw := measurable_rep.sub measurable_const
private theorem saw_bound (x : Torus) : ‖saw x‖ ≤ 1 := by
  rw [Real.norm_eq_abs,abs_le]
  unfold saw
  constructor <;> linarith [(rep_bounds x).1,(rep_bounds x).2]

private theorem rep_sub (x y : Torus) :
    rep (x-y) = if rep y ≤ rep x then rep x - rep y else rep x - rep y + 1 := by
  have hr : rep (x-y) = Int.fract (rep x - rep y) := by
    rw [← rep_coe,AddCircle.coe_sub,coe_rep,coe_rep]
  rw [hr]
  have hx := rep_bounds x
  have hy := rep_bounds y
  split_ifs with h
  · exact Int.fract_eq_self.mpr ⟨by linarith,by linarith⟩
  · rw [← Int.fract_add_one (rep x-rep y)]
    exact Int.fract_eq_self.mpr ⟨by linarith,by linarith⟩

private theorem mem_arc (x y : Torus) : y ∈ primitiveArc (rep x) ↔ rep y ≤ rep x := by
  constructor
  · rintro ⟨v,hv,rfl⟩
    rw [rep_coe,Int.fract_eq_self.mpr ⟨hv.1,hv.2.trans_lt (rep_bounds x).2⟩]
    exact hv.2
  · intro hy
    exact ⟨rep y,⟨(rep_bounds y).1,hy⟩,coe_rep y⟩

private def pot (ν : Measure Torus) (x : Torus) := ∫ y, saw (x-y) ∂ν
private def offset (ν : Measure Torus) := ∫ y, (1/2 - rep y) ∂ν

private theorem pot_int (ν : Measure Torus) [IsFiniteMeasure ν] (x : Torus) :
    Integrable (fun y => saw (x-y)) ν :=
  Integrable.of_bound (measurable_saw.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
    1 (Eventually.of_forall fun y => saw_bound _)

private theorem W_part (ν : Measure Torus) [IsFiniteMeasure ν] (x : Torus) :
    ν.real (primitiveArc (rep x)) - ν.real univ * rep x = offset ν - pot ν x := by
  have hi : Integrable (fun y : Torus => (1/2:ℝ)-rep y) ν :=
    Integrable.of_bound (measurable_const.sub measurable_rep).aestronglyMeasurable 1
      (Eventually.of_forall fun y => by rw [Real.norm_eq_abs,abs_le]; constructor <;> linarith [(rep_bounds y).1,(rep_bounds y).2])
  have hleft : Integrable ((primitiveArc (rep x)).indicator (fun _ => (1:ℝ))) ν :=
    (integrable_const _).indicator (arc_closed _).measurableSet
  rw [← integral_indicator_one (μ := ν) (arc_closed _).measurableSet,
    ← smul_eq_mul, ← integral_const, offset,pot]
  change (∫ y, (primitiveArc (rep x)).indicator (fun _ => (1:ℝ)) y ∂ν) - (∫ _ : Torus, rep x ∂ν) =
    (∫ y, 1/2 - rep y ∂ν) - ∫ y, saw (x-y) ∂ν
  rw [← integral_sub hleft (integrable_const (rep x)), ← integral_sub hi (pot_int ν x)]
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  change (primitiveArc (rep x)).indicator (fun _ => (1:ℝ)) y - rep x = 1/2-rep y-saw (x-y)
  rw [saw,rep_sub]
  by_cases h : rep y ≤ rep x
  · rw [ite_eq_left h,indicator_of_mem ((mem_arc x y).mpr h)]; ring
  · rw [ite_eq_right h,indicator_of_notMem (fun hy => h ((mem_arc x y).mp hy))]; ring

private theorem cont_pot (ν : Measure Torus) [IsFiniteMeasure ν] [NullSingletonClass ν] : Continuous (pot ν) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply continuousAt_of_dominated (F := fun u y : Torus => saw (u-y)) (bound := fun _ => (1:ℝ))
  · exact Eventually.of_forall fun u => (pot_int ν u).aestronglyMeasurable
  · exact Eventually.of_forall fun _ => Eventually.of_forall fun _ => saw_bound _
  · exact integrable_const _
  · filter_upwards [ν.ae_ne x] with y hy
    have hz : x-y ≠ ((0:ℝ):Torus) := by simpa using sub_ne_zero.mpr hy.symm
    have hc : ContinuousAt rep (x-y) := continuous_subtype_val.continuousAt.comp (AddCircle.continuousAt_equivIco 1 0 hz)
    have houter : ContinuousAt saw (x-y) := hc.sub continuousAt_const
    have hinner : ContinuousAt (fun u : Torus => u-y) x := continuousAt_id.sub continuousAt_const
    exact ContinuousAt.comp (f := fun u : Torus => u-y) (g := saw) (x := x) houter hinner

private theorem W_eq (s : Signed) (x : Torus) :
    W s x = (offset (pos s)-offset (neg s)) - (pot (pos s) x - pot (neg s) x) := by
  rw [W,s.apply_eq_posPart_real_sub_negPart_real (arc_closed _).measurableSet,
    s.apply_eq_posPart_real_sub_negPart_real MeasurableSet.univ]
  linarith only [W_part (pos s) x,W_part (neg s) x]

theorem continuous_W (s : Signed) (hs : Atomless s) : Continuous (W s) := by
  obtain ⟨hp,hn⟩ := parts_null s hs
  letI := hp
  letI := hn
  change Continuous (fun x => W s x)
  simp_rw [W_eq]
  exact continuous_const.sub ((cont_pot _).sub (cont_pot _))

private theorem coeff_saw (n : ℤ) :
    fourierCoeff (fun x : Torus => (saw x : ℂ)) n = -1/(2*π*Complex.I*n) := by
  have eqn (x : Torus) : saw x = periodizedBernoulli 1 x := by
    change rep x - 1/2 = bernoulliFun 1 (rep x)
    rw [bernoulliFun_one]
  simpa only [eqn,Function.comp_def,Nat.factorial_one,Nat.cast_one,pow_one] using
    fourierCoeff_bernoulli_eq (by decide : 1 ≠ 0) n

private theorem coeff_pot (ν : Measure Torus) [IsFiniteMeasure ν] (n : ℤ) :
    fourierCoeff (fun x => (pot ν x : ℂ)) n = fsCoeff ν n * (-1/(2*π*Complex.I*n)) := by
  let f (x y : Torus) := fourier (-n) x * (saw (x-y) : ℂ)
  have hi : Integrable (Function.uncurry f) (m.prod ν) := by
    refine Integrable.of_bound ?_ 1 ?_
    · exact (((fourier (-n)).continuous.measurable.comp measurable_fst).mul
        (Complex.continuous_ofReal.measurable.comp (measurable_saw.comp (measurable_fst.sub measurable_snd)))).aestronglyMeasurable
    · refine Eventually.of_forall fun xy => ?_
      change ‖fourier (-n) xy.1 * (saw (xy.1-xy.2) : ℂ)‖ ≤ 1
      rw [norm_mul,fourier_apply,Circle.norm_coe,one_mul,Complex.norm_real]
      exact saw_bound _
  have hx (x : Torus) : fourier (-n) x * (pot ν x : ℂ) = ∫ y, f x y ∂ν := by
    simp only [f,integral_const_mul,integral_complex_ofReal,pot]
  have hy (y : Torus) : (∫ x, f x y ∂m) = fourier (-n) y * (-1/(2*π*Complex.I*n)) := by
    have h := fourierCoeff_translate (fun u : Torus => (saw u : ℂ)) (-y) n
    rw [char_neg_arg,coeff_saw] at h
    change (∫ x, fourier (-n) x * (saw (x + -y) : ℂ) ∂m) = _ at h
    simpa only [f, sub_eq_add_neg] using h
  change (∫ x, fourier (-n) x * (pot ν x : ℂ) ∂m) = _
  simp_rw [hx]
  rw [integral_integral_swap hi]
  simp only [hy,integral_mul_const,fsCoeff]

/-- At nonzero frequency the primitive has Fourier coefficient c_n/(2πin). -/
theorem fourierCoeff_W (s : Signed) (hs : Atomless s) {n : ℤ} (hn : n ≠ 0) :
    fourierCoeff (fun x => (W s x : ℂ)) n = coeff s n / (2*π*Complex.I*n) := by
  obtain ⟨hp,hm⟩ := parts_null s hs
  letI := hp
  letI := hm
  let A : ℂ := ((offset (pos s)-offset (neg s) : ℝ) : ℂ)
  let f (ν : Measure Torus) (x : Torus) := fourier (-n) x * (pot ν x : ℂ)
  have hi (ν : Measure Torus) [IsFiniteMeasure ν] [NullSingletonClass ν] : Integrable (f ν) m :=
    ((fourier (-n)).continuous.mul (Complex.continuous_ofReal.comp (cont_pot ν))).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hconst : (∫ x, fourier (-n) x * A ∂m) = 0 := by
    change fourierCoeff (fun _ : Torus => A) n = 0
    rw [fourierCoeff_const,Pi.single_eq_of_ne hn]
  have hfun (x : Torus) : fourier (-n) x * (W s x : ℂ) =
      fourier (-n) x * A - (f (pos s) x - f (neg s) x) := by
    rw [W_eq]; simp only [Complex.ofReal_sub,mul_sub,f,A]
  change (∫ x, fourier (-n) x * (W s x : ℂ) ∂m) = _
  simp_rw [hfun]
  have hA : Integrable (fun x : Torus => fourier (-n) x * A) m :=
    ((fourier (-n)).continuous.mul continuous_const).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hdiff : Integrable (fun x => f (pos s) x - f (neg s) x) m := (hi (pos s)).sub (hi (neg s))
  rw [integral_sub hA hdiff,integral_sub (hi (pos s)) (hi (neg s)),hconst]
  change 0 - (fourierCoeff (fun x => (pot (pos s) x : ℂ)) n -
    fourierCoeff (fun x => (pot (neg s) x : ℂ)) n) = _
  rw [coeff_pot,coeff_pot,coeff]
  ring

end Holland.Counterexample.SignedDyadic
