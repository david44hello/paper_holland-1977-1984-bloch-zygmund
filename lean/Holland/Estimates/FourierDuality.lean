-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Holland.Estimates.FourierStrip
import Mathlib.Tactic

/-! # Removing the positive regularization in the Fourier interpolation bound -/

@[expose] public noncomputable section
namespace Holland.Estimates.Interpolation
open MeasureTheory Set Filter Complex Complex.HadamardThreeLines
open scoped Classical Topology

private def tilt (v : ℂ) (a p : ℝ) (z : ℂ) :=
  (v/(a:ℂ))*Complex.exp (((p:ℂ)*(1-z/2))*(Real.log a:ℂ))

private theorem tilt_bound {v z : ℂ} {a p : ℝ} (ha : 0 < a) (hv : ‖v‖ ≤ a) :
    ‖tilt v a p z‖ ≤ (a^p)^(1-z.re/2) := by
  rw [tilt,norm_mul,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha, Complex.norm_exp]
  have he : (((p:ℂ)*(1-z/2))*(Real.log a:ℂ)).re = Real.log a * (p*(1-z.re/2)) := by
    simp [Complex.mul_re,Complex.sub_re,Complex.div_re]; ring
  rw [he,← Real.rpow_def_of_pos ha,Real.rpow_mul ha.le]
  exact mul_le_of_le_one_left (Real.rpow_nonneg (Real.rpow_nonneg ha.le _) _) ((div_le_one ha).mpr hv)

private theorem tilt_val {v : ℂ} {a p θ : ℝ} (ha : 0 < a) (ht : p*(1-θ/2)=1) :
    tilt v a p (θ:ℂ) = v := by
  have hc : (p:ℂ)*(1-(θ:ℂ)/2) = 1 := by exact_mod_cast ht
  rw [tilt,hc,one_mul,← Complex.ofReal_exp,Real.exp_log ha,div_mul_cancel₀ _ (by exact_mod_cast ha.ne')]

theorem pairing_regularized (s : Finset ℤ) (f : C(Torus,ℂ)) (v : ℤ → ℂ)
    {p δ : ℝ} (hp : 1 < p) (hp2 : p < 2) (hδ : 0 < δ) :
    ‖pairing s f v‖ ≤ ((∫ x, (‖f x‖+δ)^p ∂haar)*(∑ k ∈ s, (‖v k‖+δ)^p))^p⁻¹ := by
  let θ := 2 - 2/p
  have hp0 : 0 < p := by linarith
  have ht : p*(1-θ/2) = 1 := by dsimp [θ]; field_simp; ring
  have eθ : 1-θ/2 = p⁻¹ := by dsimp [θ]; ring
  have hθ : (θ:ℂ) ∈ verticalStrip 0 1 := by
    change 0 < θ ∧ θ < 1
    constructor <;> dsimp [θ] <;> field_simp <;> linarith
  let a (x : Torus) := ‖f x‖+δ
  let b (k : ℤ) := ‖v k‖+δ
  have ha (x : Torus) : 0 < a x := add_pos_of_nonneg_of_pos (norm_nonneg _) hδ
  have hb (k : ℤ) : 0 < b k := add_pos_of_nonneg_of_pos (norm_nonneg _) hδ
  have ac : Continuous a := f.continuous.norm.add continuous_const
  let phase : C(Torus,ℂ) := ⟨fun x => f x/(a x:ℂ),
    f.continuous.div (Complex.continuous_ofReal.comp ac) (fun x => by exact_mod_cast (ha x).ne')⟩
  let logA : C(Torus,ℂ) := ⟨fun x => (Real.log (a x):ℂ),
    Complex.continuous_ofReal.comp (ac.log fun x => (ha x).ne')⟩
  let X : C(Torus,ℝ) := ⟨fun x => (a x)^p,(Real.continuous_rpow_const hp0.le).comp ac⟩
  let F := family phase logA p
  have hF (z : ℂ) (x : Torus) : F z x = tilt (f x) (a x) p z := family_eval .. 
  have atθ : F (θ:ℂ) = f := by ext x; rw [hF,tilt_val (ha x) ht]
  have dualθ : (fun k => tilt (v k) (b k) p (θ:ℂ)) = v := funext fun k => tilt_val (hb k) ht
  have result := strip_pair s F (fun z k => tilt (v k) (b k) p z) (family_diff phase logA p)
    (fun k _ => by unfold tilt; fun_prop) X (fun k => b k^p)
    (fun x => Real.rpow_nonneg (ha x).le _) (fun k _ => Real.rpow_nonneg (hb k).le _)
    (fun z _ x => by rw [hF]; exact tilt_bound (ha x) (le_add_of_nonneg_right hδ.le))
    (fun z _ k _ => tilt_bound (hb k) (le_add_of_nonneg_right hδ.le)) hθ
  rw [atθ,dualθ] at result
  simpa [X,a,b,Complex.ofReal_re,eθ] using result

theorem pairing_lp (s : Finset ℤ) (f : C(Torus,ℂ)) (v : ℤ → ℂ)
    {p : ℝ} (hp : 1 < p) (hp2 : p < 2) :
    ‖pairing s f v‖ ≤ ((∫ x, ‖f x‖^p ∂haar)*(∑ k ∈ s, ‖v k‖^p))^p⁻¹ := by
  have hp0 : 0 ≤ p := by linarith
  let A (δ : ℝ) := ∫ x, (‖f x‖+δ)^p ∂haar
  let B (δ : ℝ) := ∑ k ∈ s, (‖v k‖+δ)^p
  have ha : Continuous A := by
    have h := continuous_parametric_integral_of_continuous (μ := haar)
      (f := fun (δ : ℝ) (x : Torus) => (‖f x‖+δ)^p) (by
        exact (Real.continuous_rpow_const hp0).comp ((f.continuous.comp continuous_snd).norm.add continuous_fst))
      (isCompact_univ : IsCompact (Set.univ : Set Torus))
    simpa [A] using h
  have hb : Continuous B := continuous_finsetSum _ fun k _ => (Real.continuous_rpow_const hp0).comp
    (continuous_const.add continuous_id)
  have hlim := ((Real.continuous_rpow_const (inv_nonneg.mpr hp0)).comp (ha.mul hb)).continuousAt
    (x := (0:ℝ))
  have hδ : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ := self_mem_nhdsWithin
  have he : ∀ᶠ δ in 𝓝[>] (0:ℝ), ‖pairing s f v‖ ≤ (A δ*B δ)^p⁻¹ :=
    hδ.mono fun _ h => pairing_regularized s f v hp hp2 h
  have res := ge_of_tendsto hlim.continuousWithinAt he
  simpa [Function.comp_apply,A,B] using res

end Holland.Estimates.Interpolation
