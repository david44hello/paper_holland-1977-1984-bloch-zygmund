-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Holland.Counterexample.Witness
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Tactic

/-! # Weak convergence of the full sequence of product measures -/

@[expose] public noncomputable section

namespace Holland.Counterexample

open MeasureTheory Filter Set
open scoped Topology

private theorem test_lipschitz (ν : ProbabilityMeasure Torus) (f g : C(Torus, ℂ)) :
    dist (∫ x, f x ∂(ν : Measure Torus)) (∫ x, g x ∂(ν : Measure Torus)) ≤ dist f g := by
  have hi (b : C(Torus,ℂ)) := b.continuous.integrable_of_hasCompactSupport
    (μ := (ν : Measure Torus)) (HasCompactSupport.of_compactSpace _)
  rw [dist_eq_norm, dist_eq_norm, ← integral_sub (hi f) (hi g)]
  have h := norm_integral_le_of_norm_le_const (μ := (ν : Measure Torus))
    (f := fun x => f x - g x) (C := ‖f-g‖)
    (ae_of_all _ (fun x => ContinuousMap.norm_coe_le_norm (f-g) x))
  simpa using h

theorem tendsto_of_stable_fourier (P : ℕ → ProbabilityMeasure Torus) (ν : ProbabilityMeasure Torus)
    (h : ∀ n : ℤ, ∀ᶠ t in atTop, fsCoeff (P t) n = fsCoeff ν n) :
    Tendsto P atTop (𝓝 ν) := by
  classical
  have stable (g : C(Torus,ℂ)) (hg : g ∈ Submodule.span ℂ (Set.range (@fourier (1:ℝ)))) :
      ∀ᶠ t in atTop, (∫ x, g x ∂(P t : Measure Torus)) = ∫ x, g x ∂(ν : Measure Torus) := by
    have hi (b : C(Torus,ℂ)) (m : ProbabilityMeasure Torus) :=
      b.continuous.integrable_of_hasCompactSupport (μ := (m : Measure Torus))
        (HasCompactSupport.of_compactSpace _)
    induction hg using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨n,rfl⟩ := hx
      simpa only [fsCoeff, neg_neg] using h (-n)
    | zero => simp
    | add f g _ _ hf hg =>
      filter_upwards [hf,hg] with t ht hu
      simp only [ContinuousMap.add_apply, integral_add (hi f _) (hi g _), ht, hu]
    | smul a f _ hf =>
      filter_upwards [hf] with t ht
      simp only [ContinuousMap.smul_apply, smul_eq_mul, integral_const_mul, ht]
  apply (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).2
  intro f
  let b := f.toContinuousMap
  have hb : b ∈ (Submodule.span ℂ (Set.range (@fourier (1:ℝ)))).topologicalClosure := by
    rw [span_fourier_closure_eq_top]; trivial
  change b ∈ closure ((Submodule.span ℂ (Set.range (@fourier (1:ℝ)))) : Set C(Torus, ℂ)) at hb
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨g,hg,hd⟩ := Metric.mem_closure_iff.mp hb (ε/3) (by linarith)
  filter_upwards [stable g hg] with t ht
  have h₁ := test_lipschitz (P t) b g
  have h₂ := test_lipschitz ν g b
  rw [ht] at h₁
  rw [dist_comm g b] at h₂
  change dist (∫ x, b x ∂(P t : Measure Torus)) (∫ x, b x ∂(ν : Measure Torus)) < ε
  exact (dist_triangle _ (∫ x, g x ∂(ν : Measure Torus)) _).trans_lt (by linarith)

theorem probability_ext_fourier {m ν : ProbabilityMeasure Torus}
    (h : ∀ n : ℤ, fsCoeff m n = fsCoeff ν n) : m = ν :=
  tendsto_nhds_unique (tendsto_const_nhds (x := m) (f := (atTop : Filter ℕ)))
    (tendsto_of_stable_fourier (fun _ => m) ν (fun n => Eventually.of_forall (fun _ => h n)))

namespace Construction

theorem tendsto_probabilities : Tendsto (StageMoments.probability separation factors) atTop (𝓝 μ) := by
  apply tendsto_of_stable_fourier
  intro n
  let t := n.natAbs
  have hn : |n| ≤ (radius t : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast radius_strictMono.id_le t
  filter_upwards [eventually_ge_atTop t] with u hu
  rw [fsCoeff_on_radius t n hn]
  change fsCoeff (Laurent.densityMeasure _) n = _
  rw [Laurent.fsCoeff_densityMeasure (StageMoments.even_stageProduct factors L u)
    (StageMoments.nonneg_stageProduct factors L u), ← density_eq_product, coeff_stable hu hn]

end Construction
end Holland.Counterexample
