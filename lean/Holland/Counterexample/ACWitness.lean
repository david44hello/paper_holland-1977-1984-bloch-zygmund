-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Holland.Counterexample.ACRegularity
public import Holland.Counterexample.ACCompletion
import Mathlib.Tactic

/-! # An absolutely continuous single-square counterexample

The boundary function has squared norm one third. Its normalized square has
dyadic block sums tending to zero and infinite second moment.
-/

@[expose] public noncomputable section

namespace Holland.Counterexample.ACWitness

open MeasureTheory Filter Set AnalyticFactor
open scoped Topology ENNReal
open ACSequence ACCompletion

theorem summable_terms : Summable fun i => ‖polynomialL2 (term i)‖ := by
  apply summable_of_dyadic_energy
  intro i
  have h := term_norm i
  rw [square_integral] at h
  exact h.le

def g : Boundary := boundary term
def G : ℂ → ℂ := diskFunction g
def P (x : Torus) : ℝ := 3 * ‖g x‖^2

theorem partial_eq (s : ℕ) : ACCompletion.partialPoly term s = ACSequence.partialPoly s :=
  (partial_sum s).symm

theorem g_norm : ‖g‖^2 = 1/3 := by
  have h := ((tendsto_partial summable_terms).norm.pow 2)
  have he (s : ℕ) : ‖polynomialL2 (ACCompletion.partialPoly term s)‖^2 = (1-(1/4:ℝ)^s)/3 := by
    rw [partial_eq, norm_polynomialL2_sq]
    exact square_const s
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1/4:ℝ)) (by norm_num)
  have ht : Tendsto (fun s : ℕ => (1-(1/4:ℝ)^s)/3) atTop (𝓝 (1/3)) := by
    simpa using ((tendsto_const_nhds (x := (1:ℝ))).sub hp).div_const 3
  exact tendsto_nhds_unique h (ht.congr fun s => (he s).symm)

theorem normalized (x : Torus) : P x = ‖g x‖^2 / ‖g‖^2 := by rw [P, g_norm]; ring
theorem P_nonneg (x : Torus) : 0 ≤ P x := by unfold P; positivity
theorem P_integrable : Integrable P haar := (integrable_square g).const_mul 3

def scaled : Measure Torus := (3 : ℝ≥0∞) • squareMeasure g

theorem scaled_density : scaled = haar.withDensity (fun t => ENNReal.ofReal (P t)) := by
  rw [scaled, squareMeasure, ← withDensity_smul' (μ := circleMeasure) (3:ℝ≥0∞) _ (by norm_num)]
  congr 1
  ext t
  simp only [Pi.smul_apply, smul_eq_mul, P, ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 3)]
  norm_num

def ν : ProbabilityMeasure Torus := ⟨scaled, ⟨by
  rw [scaled, Measure.smul_apply, squareMeasure_univ, g_norm, smul_eq_mul]
  norm_num [ENNReal.ofReal_div_of_pos]
  exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)⟩⟩

theorem coeff_limit (n : ℤ) : Tendsto (fun s => (((square s).coeff n * 3 : ℝ) : ℂ))
    atTop (𝓝 (fsCoeff ν n)) := by
  have h := (tendsto_autocorrelation_coeff summable_terms n).mul_const (3:ℂ)
  have hs : fsCoeff ν n = fsCoeff (squareMeasure g) n * 3 := by
    change (∫ x, fourier (-n) x ∂((3:ℝ≥0∞) • squareMeasure g)) = _
    rw [integral_smul_measure]
    simp only [fsCoeff, Complex.real_smul]
    norm_num
    ring
  rw [hs]
  simpa only [partial_eq, square, Complex.ofReal_mul, Complex.ofReal_ofNat, g] using h

theorem nonnegative : NonnegCoefficients ν := by
  intro n
  have hi := Complex.continuous_im.continuousAt.tendsto.comp (coeff_limit n)
  have hr := Complex.continuous_re.continuousAt.tendsto.comp (coeff_limit n)
  constructor
  · apply tendsto_nhds_unique hi
    simpa only [Function.comp_def, Complex.ofReal_im] using
      (tendsto_const_nhds (f := atTop) (x := (0:ℝ)) : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0))
  · apply ge_of_tendsto hr
    exact Eventually.of_forall fun s => mul_nonneg (square_nonnegative s n) (by norm_num)

theorem tendsto_blocks : Tendsto (blockSum ν) atTop (𝓝 0) := block_decay ν coeff_limit

theorem zygmund : Zygmund ν := by
  obtain ⟨c,hc⟩ := tendsto_blocks.bddAbove_range
  exact (approximation ν coeff_limit).zygmund fun k => hc ⟨k,rfl⟩

theorem littleZygmund : LittleZygmund ν :=
  (approximation ν coeff_limit).littleZygmund tendsto_blocks

theorem coeff_eq_density (n : ℤ) : fsCoeff ν n = fourierCoeff (fun x => (P x : ℂ)) n := by
  change (∫ x, fourier (-n) x ∂scaled) = _
  rw [scaled_density, integral_withDensity_eq_integral_toReal_smul₀
    (f := fun t : Torus => ENNReal.ofReal (P t)) (ENNReal.measurable_ofReal.comp_aemeasurable P_integrable.aemeasurable)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards with x
  rw [ENNReal.toReal_ofReal (P_nonneg _), Complex.real_smul]
  exact mul_comm _ _

theorem not_memLp : ¬ MemLp P 2 haar := by
  intro hp
  have hc : MemLp (fun x => (P x : ℂ)) 2 circleMeasure := hp.ofReal
  let v : Boundary := hc.toLp _
  have he (n : ℤ) : fourierCoeff v n = fsCoeff ν n :=
    (congrFun (fourierCoeff_congr_ae hc.coeFn_toLp) n).trans (coeff_eq_density n).symm
  exact square_divergence ν coeff_limit (by simpa only [he] using (hasSum_sq_coeff v).summable)

theorem second_moment : (∫⁻ t, ENNReal.ofReal (P t^2) ∂haar) = ∞ := by
  by_contra hn
  let f := fun t => ENNReal.ofReal (P t^2)
  have hm : AEMeasurable f haar := ENNReal.measurable_ofReal.comp_aemeasurable
    (P_integrable.aemeasurable.pow_const 2)
  have h := (integrable_toReal_iff hm (Eventually.of_forall fun _ => ENNReal.ofReal_ne_top)).2 hn
  have hcast (x : Torus) : (f x).toReal = P x^2 := ENNReal.toReal_ofReal (sq_nonneg _)
  apply not_memLp
  apply (memLp_two_iff_integrable_sq P_integrable.aestronglyMeasurable).2
  simpa only [hcast] using h

/-- All clauses concern the same holomorphic function and its L² boundary trace. -/
theorem single_square :
    Paper.HardyTwo G ∧ HasTaylorCoefficients G (fun n => fourierCoeff g (n : ℤ)) ∧
    (∀ n : ℕ, (fourierCoeff g (n : ℤ)).im = 0 ∧ 0 ≤ (fourierCoeff g (n : ℤ)).re) ∧
    Tendsto (fun r : ℝ => ∫ t, ‖G ((r:ℂ)*fourier 1 t)-g t‖^2 ∂haar) (𝓝[<] 1) (𝓝 0) ∧
    ‖g‖^2 = 1/3 ∧ (∀ t, P t = ‖g t‖^2 / ‖g‖^2) ∧ Integrable P haar ∧
    ¬ MemLp P 2 haar ∧ (ν : Measure Torus) = haar.withDensity (fun t => ENNReal.ofReal (P t)) ∧
    NonnegCoefficients ν ∧ Tendsto (blockSum ν) atTop (𝓝 0) ∧ LittleZygmund ν ∧ Zygmund ν ∧
    (∫⁻ t, ENNReal.ofReal (P t^2) ∂haar) = ∞ := by
  have ha (i : ℕ) : Analytic (term i) := fun n hn => by
    have := term_high i n hn
    omega
  obtain ⟨h₁,h₂,h₃,h₄⟩ := analytic_completion summable_terms ha term_nonnegative
  exact ⟨h₁,h₂,h₃,h₄,g_norm,normalized,P_integrable,not_memLp,scaled_density,
    nonnegative,tendsto_blocks,littleZygmund,zygmund,second_moment⟩

end Holland.Counterexample.ACWitness
