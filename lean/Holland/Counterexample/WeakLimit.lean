-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Holland.Defs.Basic
public import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-! # A common weak limit for stabilized Fourier coefficients and moment integrals -/

@[expose] public noncomputable section

namespace Holland.Counterexample

open MeasureTheory Filter
open scoped Topology

def tailU : Ultrafilter ℕ := Ultrafilter.of atTop

/-- A single choice of weak cluster measure works for every continuous test. -/
def weakLimit (P : ℕ → ProbabilityMeasure Torus) : ProbabilityMeasure Torus :=
  (Ultrafilter.map P tailU).lim

private theorem tendsto_weakLimit (P : ℕ → ProbabilityMeasure Torus) :
    Tendsto P (tailU : Filter ℕ) (𝓝 (weakLimit P)) :=
  by simpa only [Tendsto, ← Ultrafilter.coe_map, weakLimit] using (Ultrafilter.map P tailU).le_nhds_lim

theorem integral_weakLimit {𝕜 : Type*} [RCLike 𝕜] (P : ℕ → ProbabilityMeasure Torus)
    (f : C(Torus, 𝕜)) {a : 𝕜}
    (h : ∀ᶠ t in atTop, (∫ x, f x ∂(P t : Measure Torus)) = a) :
    (∫ x, f x ∂(weakLimit P : Measure Torus)) = a := by
  have hc := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto 𝕜).1
    (tendsto_weakLimit P) (BoundedContinuousFunction.mkOfCompact f)
  have he : (fun t => ∫ x, f x ∂(P t : Measure Torus)) =ᶠ[↑tailU] (fun _ => a) :=
    h.filter_mono (Ultrafilter.of_le _)
  exact tendsto_nhds_unique hc (tendsto_const_nhds.congr' he.symm)

theorem fsCoeff_weakLimit (P : ℕ → ProbabilityMeasure Torus) (n : ℤ) {z : ℂ}
    (h : ∀ᶠ t in atTop, fsCoeff (P t) n = z) : fsCoeff (weakLimit P) n = z :=
  integral_weakLimit P (fourier (-n)) h

theorem even_weakLimit (P : ℕ → ProbabilityMeasure Torus)
    (h : ∀ t, EvenMeasure (P t)) : EvenMeasure (weakLimit P) := by
  have hn : Continuous (fun x : Torus => -x) := continuous_neg
  let flip (ν : ProbabilityMeasure Torus) : ProbabilityMeasure Torus :=
    ν.map (fun x : Torus => -x)
  have hc : Continuous flip := ProbabilityMeasure.continuous_map hn
  have ht := (hc.tendsto _).comp (tendsto_weakLimit P)
  have he (t : ℕ) : flip (P t) = P t := Subtype.ext (h t)
  have eqn : flip (weakLimit P) = weakLimit P := by
    apply tendsto_nhds_unique ht
    exact (tendsto_weakLimit P).congr (fun t => (he t).symm)
  exact congrArg (fun μ : ProbabilityMeasure Torus => (μ : Measure Torus)) eqn

end Holland.Counterexample
