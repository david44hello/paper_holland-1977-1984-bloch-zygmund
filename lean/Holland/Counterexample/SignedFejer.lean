-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Holland.Counterexample.SignedDifference
import Holland.Counterexample.AnalyticFactor
import all Holland.Counterexample.Laurent
import Mathlib.Tactic

/-! # A modulated Fejér test for positive Fourier digits

For M=2N the test is e₋₁ times the square of the sum of the characters
e₀,...,e₋₍ₘ₋₁₎. Its absolute value has integral M. Pairing it with the
second difference samples positive frequencies 1+i+j. For each i<N
the entire N-th dyadic interval appears in that row.
-/

@[expose] public noncomputable section
namespace Holland.Counterexample.SignedDyadic

open MeasureTheory Filter Set
open scoped Topology Real

private def dirPoly (M : ℕ) : Spectrum := ∑ i ∈ Finset.range M, AddMonoidAlgebra.single (-(i:ℤ)) 1

private theorem dir_eval (M : ℕ) (x : Torus) :
    Laurent.eval (dirPoly M) x = ∑ i ∈ Finset.range M, fourier (-(i:ℤ)) x := by
  simp only [dirPoly,Laurent.eval_sum,Laurent.eval_single,Complex.ofReal_one,one_mul]

private theorem dir_mass (M : ℕ) : (∫ x, ‖Laurent.eval (dirPoly M) x‖^2 ∂m) = M := by
  change (∫ x, ‖Laurent.eval (dirPoly M) x‖^2 ∂haar) = (M : ℝ)
  rw [AnalyticFactor.square_integral (dirPoly M)]
  unfold Laurent.autocorrelation dirPoly
  rw [Finset.sum_mul]
  simp only [map_sum,Laurent.invert_single,neg_neg,Finset.mul_sum,AddMonoidAlgebra.single_mul_single,
    one_mul, AddMonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply,AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply]
  have he (i j : ℕ) : -(i:ℤ)+(j:ℤ) = 0 ↔ j = i := by omega
  calc
    _ = ∑ _i ∈ Finset.range M, (1:ℝ) := by
      apply Finset.sum_congr rfl
      intro i hi
      simp only [he,Finset.sum_ite_eq',hi,ite_true]
    _ = _ := by simp

private def test (M : ℕ) (x : Torus) : ℂ := fourier (-1) x * (Laurent.eval (dirPoly M) x)^2

private theorem test_norm (M : ℕ) (x : Torus) : ‖test M x‖ = ‖Laurent.eval (dirPoly M) x‖^2 := by
  rw [test,norm_mul,fourier_apply,Circle.norm_coe,one_mul,norm_pow]

private theorem pairing (s : Signed) (hs : Atomless s) (h : ℝ) (M : ℕ) :
    (∫ x, test M x * (delta s h x : ℂ) ∂m) =
      ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M, dc s h ((i+j+1:ℕ):ℤ) := by
  let f (i j : ℕ) (x : Torus) := fourier (-((i+j+1:ℕ):ℤ)) x * (delta s h x : ℂ)
  have hc (i j : ℕ) : Continuous (f i j) :=
    (fourier _).continuous.mul (Complex.continuous_ofReal.comp (continuous_delta s hs h))
  have hf (x : Torus) : test M x * (delta s h x : ℂ) =
      ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M, f i j x := by
    rw [test,dir_eval,pow_two,Finset.sum_mul]
    simp only [Finset.mul_sum,Finset.sum_mul,f,Nat.cast_add,Nat.cast_one,neg_add_rev,fourier_add]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  simp_rw [hf]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i _
    rw [integral_finsetSum]
    · rfl
    · intro j _
      exact (hc i j).integrable_of_hasCompactSupport (.of_compactSpace _)
  · intro i _
    exact (continuous_finsetSum _ fun j _ => hc i j).integrable_of_hasCompactSupport (.of_compactSpace _)

private theorem rows_bound (s : Signed) (hs : Atomless s) (hc : Nonnegative s) (M : ℕ) (h T : ℝ)
    (ht : ∀ x, |delta s h x| ≤ T) :
    (∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M, weight s h (i+j+1)) ≤ T*M := by
  let S := ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M, weight s h (i+j+1)
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => weight_nonneg s hc _ _
  have he : (∫ x, test M x * (delta s h x : ℂ) ∂m) = Complex.I * (S : ℂ) := by
    rw [pairing s hs]
    simp only [dc_nat s hs hc,S,Complex.ofReal_sum,Finset.mul_sum]
  calc
    _ = ‖∫ x, test M x * (delta s h x : ℂ) ∂m‖ := by
      rw [he,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hS]
    _ ≤ ∫ x, T * ‖Laurent.eval (dirPoly M) x‖^2 ∂m := by
      apply norm_integral_le_of_norm_le
      · exact (continuous_const.mul ((Laurent.continuous_eval _).norm.pow 2)).integrable_of_hasCompactSupport
          (.of_compactSpace _)
      · apply Eventually.of_forall
        intro x
        rw [norm_mul,test_norm,Complex.norm_real,Real.norm_eq_abs,mul_comm T]
        exact mul_le_mul_of_nonneg_left (ht x) (sq_nonneg _)
    _ = _ := by rw [integral_const_mul,dir_mass]

private theorem block_in_rows (v : ℕ → ℝ) (hv : ∀ n, 0 ≤ v n) (k : ℕ) :
    (2:ℝ)^k * (∑ n ∈ dyadicBlock k, v n) ≤
      ∑ i ∈ Finset.range (2*2^k), ∑ j ∈ Finset.range (2*2^k), v (i+j+1) := by
  let N : ℕ := 2^k
  have row (i : ℕ) (hi : i < N) : (∑ n ∈ dyadicBlock k, v n) ≤
      ∑ j ∈ Finset.range (2*N), v (i+j+1) := by
    have bounds {n : ℕ} (hn : n ∈ dyadicBlock k) : N ≤ n ∧ n < 2*N := by
      obtain ⟨ha,hb⟩ := Finset.mem_Ico.mp hn
      rw [pow_succ] at hb
      exact ⟨ha,by dsimp [N]; omega⟩
    apply Finset.sum_le_sum_of_injOn (fun n => n-i-1)
    · intro n hn z hz he
      have := bounds hn
      have := bounds hz
      dsimp at he
      omega
    · intro j hj
      obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hj
      have := bounds hn
      apply Finset.mem_range.mpr
      omega
    · intro n hn
      have := bounds hn
      exact le_of_eq (congrArg v (by omega))
    · exact fun _ _ _ => hv _
  calc
    _ = ∑ _i ∈ Finset.range N, ∑ n ∈ dyadicBlock k, v n := by simp [N]
    _ ≤ ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (2*N), v (i+j+1) :=
      Finset.sum_le_sum fun i hi => row i (Finset.mem_range.mp hi)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by dsimp [N]; omega))
      fun _ _ _ => Finset.sum_nonneg fun _ _ => hv _

def testStep (k : ℕ) : ℝ := π / (2*(2:ℝ)^k)
theorem testStep_pos (k : ℕ) : 0 < testStep k := by unfold testStep; positivity

theorem testStep_tendsto : Tendsto testStep atTop (𝓝 0) := by
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (2:ℝ)⁻¹)
    (by norm_num)).const_mul (π/2)
  have he : testStep = fun k : ℕ => (π/2)*((2:ℝ)⁻¹)^k := by
    funext k
    rw [testStep, inv_pow]
    field_simp <;> ring
  rw [he]
  simpa only [mul_zero] using ht

private theorem coeff_le_weight (s : Signed) (hc : Nonnegative s) {k n : ℕ} (hn : n ∈ dyadicBlock k) :
    ‖coeff s n‖ ≤ (2*π*(2:ℝ)^k)*weight s (testStep k) n := by
  obtain ⟨ha,hb⟩ := Finset.mem_Ico.mp hn
  have hlo : (2:ℝ)^k ≤ n := by exact_mod_cast ha
  have hup : (n:ℝ) ≤ 2*(2:ℝ)^k := by rw [pow_succ] at hb; exact_mod_cast (show n ≤ 2*2^k by omega)
  have hn' : 0 < (n:ℝ) := (by positivity : (0:ℝ) < 2^k).trans_le hlo
  have hc₀ : Real.cos ((n:ℝ)*testStep k) ≤ 0 := by
    apply Real.cos_nonpos_of_pi_div_two_le_of_le
    · rw [testStep,← mul_div_assoc,le_div_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right hlo Real.pi_pos.le]
    · rw [testStep,← mul_div_assoc,div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right hup Real.pi_pos.le,
        mul_pos Real.pi_pos (by positivity : (0:ℝ) < 2^k)]
  have hfac : 2 ≤ multiplier ((n:ℝ)*testStep k) := by unfold multiplier; linarith
  rw [coeff_norm s hc,weight,← mul_div_assoc, le_div_iff₀ (by positivity)]
  calc
    _ ≤ (coeff s n).re * (2*π*(2*(2:ℝ)^k)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hup (by positivity)) (hc n).2
    _ = (2*π*(2:ℝ)^k) * (2*(coeff s n).re) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hfac (hc n).2) (by positivity)

/-- The test at h = π/(2·2^k) controls one entire block by 2π² times
the bound on the normalized second difference at this particular step. -/
theorem block_at_testStep (s : Signed) (hs : Atomless s) (hc : Nonnegative s) (k : ℕ) {C : ℝ}
    (hC : ∀ θ, |secondDifference (radianPrimitive s) θ (testStep k)| ≤ C*testStep k) :
    blocks s k ≤ 2*π^2*C := by
  let v := weight s (testStep k)
  have ht (x : Torus) : |delta s (testStep k) x| ≤ C*testStep k := by
    simpa only [← delta_phase,phase_angle] using hC (2*π*rep x)
  have hrow := (block_in_rows v (weight_nonneg s hc _) k).trans
    (rows_bound s hs hc (2*2^k) _ _ ht)
  have hp : (0:ℝ) < 2^k := by positivity
  have hv : (∑ n ∈ dyadicBlock k, v n) ≤ 2*C*testStep k := by
    apply (le_of_mul_le_mul_left _ hp)
    push_cast at hrow
    linarith
  calc
    blocks s k ≤ (2*π*(2:ℝ)^k) * ∑ n ∈ dyadicBlock k, v n :=
      compare_block fun _ hn => coeff_le_weight s hc hn
    _ ≤ _ := (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 2*π*(2:ℝ)^k)).trans_eq (by
      unfold testStep
      field_simp
      <;> ring)

end Holland.Counterexample.SignedDyadic
