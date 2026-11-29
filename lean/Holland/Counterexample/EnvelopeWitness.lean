-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Holland.Counterexample.EnvelopeHarmonic
public import Holland.Counterexample.EnvelopeDyadic
public import Holland.Counterexample.BlockLimit
public import Holland.Counterexample.Energy

/-! # A singular counterexample under each divergent monotone envelope -/

@[expose] public noncomputable section
namespace Holland.Counterexample.Envelope

open MeasureTheory Filter

structure Data where
  b : ℕ → ℝ
  decreasing : Antitone b
  nonneg : ∀ k, 0 ≤ b k
  divergent : ¬ Summable (fun j => b j / ((j:ℝ)+1))

variable (E : Data)

theorem positive (k : ℕ) : 0 < E.b k := positive_of_divergence E.decreasing E.nonneg E.divergent k

def target (s : Construction.Stage) := max (4*E.b 0) (2*spectrumMass s.polynomial)

def sizeFor (s : Construction.Stage) : ℕ :=
  (exists_weight_stage E.decreasing E.nonneg E.divergent (Construction.exponent s) (target E s)).choose

def next (s : Construction.Stage) : Construction.Stage :=
  let n := sizeFor E s
  let e := Construction.exponent s
  let L := (2:ℕ)^e
  ⟨s.radius + L*frequency n,
    s.polynomial * dilate (L:ℕ) (EnvelopeFactor.factor (EnvelopeFactor.sample E.b e) n)⟩

def stage : ℕ → Construction.Stage
  | 0 => ⟨0,1⟩
  | n+1 => next E (stage n)

def R (i : ℕ) := sizeFor E (stage E i)
def ell (i : ℕ) := Construction.exponent (stage E i)
def L (i : ℕ) : ℤ := 2^(ell E i)
def u (i : ℕ) := EnvelopeFactor.sample E.b (ell E i)
def q (i : ℕ) := EnvelopeFactor.factor (u E i) (R E i)
def p (i : ℕ) := (stage E i).polynomial
def D (i : ℕ) := (stage E i).radius

theorem chosen (i : ℕ) : 2 ≤ R E i ∧ target E (stage E i) ≤ EnvelopeFactor.mass (u E i) (R E i) :=
  (exists_weight_stage E.decreasing E.nonneg E.divergent _ _).choose_spec

theorem R_pos (i : ℕ) : 0 < R E i := lt_of_lt_of_le (by decide : 0 < 2) (chosen E i).1

theorem u_pos (i j : ℕ) : 0 < u E i j := positive E _

theorem norm_mass (i : ℕ) : 4*E.b 0 ≤ EnvelopeFactor.mass (u E i) (R E i) :=
  (le_max_left ..).trans (chosen E i).2

theorem p_mass (i : ℕ) : 2*spectrumMass (p E i) ≤ EnvelopeFactor.mass (u E i) (R E i) :=
  (le_max_right ..).trans (chosen E i).2

theorem gap (t : ℕ) : 8*((D E t:ℤ)+1) < L E t := by
  change 8*((D E t:ℤ)+1) < (2:ℤ)^(D E t+4)
  rw [pow_add]; norm_num
  have h : (D E t:ℤ) < (2:ℤ)^D E t := by exact_mod_cast (Nat.lt_two_pow_self (n := D E t))
  omega

theorem L_pos (i : ℕ) : 0 < L E i := by unfold L; positivity

theorem D_succ (i : ℕ) : D E (i+1) = D E i + (2:ℕ)^(ell E i)*frequency (R E i) := rfl

theorem D_strict : StrictMono (D E) := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [D_succ]
  have h := Nat.mul_pos (show 0 < (2:ℕ)^ell E i by positivity) (show 0 < frequency (R E i) by unfold frequency; positivity)
  omega

theorem p_succ (i : ℕ) : p E (i+1) = p E i * dilate (L E i) (q E i) := by
  simp only [p,stage,next,ell,L,q,u,R,Nat.cast_pow,Nat.cast_ofNat]

theorem D_sum (t : ℕ) : (D E t:ℤ) = ∑ i ∈ Finset.range t, |L E i| * (frequency (R E i):ℤ) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [D_succ,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,ih,Finset.sum_range_succ,
      abs_of_pos (L_pos E t)]; rfl

def sep : StageMoments.Separation (q E) (L E) (fun i => |L E i| * frequency (R E i)) :=
  StageMoments.Separation.of_undilated (fun i => frequency (R E i))
    (fun i => EnvelopeFactor.within_square _ _) (fun i => by rw [← D_sum]; linarith [gap E i, Int.natCast_nonneg (D E i)])

def F : StageMoments.DensityFactors (q E) :=
  ⟨fun i => EnvelopeFactor.square_even _ _, fun i => EnvelopeFactor.square_eval_nonneg _ _,
    fun i => EnvelopeFactor.factor_coeff_zero (u_pos E i) (R_pos E i)⟩

theorem p_prod (i : ℕ) : p E i = StageMoments.stageProduct (q E) (L E) i := by
  induction i with
  | zero => simp [p,stage,StageMoments.stageProduct]
  | succ i ih => simp only [p_succ,ih,StageMoments.stageProduct,Finset.prod_range_succ]

theorem within_p (i : ℕ) : Within (p E i) (D E i) := by
  rw [p_prod,StageMoments.stageProduct,D_sum]
  exact StageMoments.within_prod (Finset.range i) (fun j _ => (sep E).within j)

theorem p_nonneg (i : ℕ) : Laurent.CoeffNonneg (p E i) := by
  induction i with
  | zero =>
    intro n
    change 0 ≤ (1:Spectrum).coeff n
    rw [AddMonoidAlgebra.one_def,AddMonoidAlgebra.coeff_single,Finsupp.single_apply]
    split <;> norm_num
  | succ i ih =>
    intro n
    rw [p_succ,coeff_mul_dilate]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (ih _) (EnvelopeFactor.square_coeff_nonneg _ _
      (fun t => (EnvelopeFactor.weight_pos (u_pos E i) (R_pos E i) t).le) j)

theorem block_bound (i k : ℕ) : spectrumBlockSum (p E i) k ≤ E.b k := by
  induction i generalizing k with
  | zero =>
    have hz : Within (p E 0) 0 := StageMoments.within_one
    rw [spectrumBlockSum_eq_zero_of_within hz (by positivity)]
    exact E.nonneg k
  | succ i ih =>
    rw [p_succ]
    exact EnvelopeDyadic.spectrumBlockSum_sampledFactor_le (within_p E i) (gap E i)
      (p_nonneg E i) (positive E) E.decreasing (R_pos E i) (p_mass E i) ih k

def law : ProbabilityMeasure Torus := weakLimit (StageMoments.probability (sep E) (F E))

theorem even : EvenMeasure (law E) :=
  even_weakLimit _ (fun i => Laurent.evenMeasure_densityMeasure _)

theorem sq_moments (i : ℕ) : 7/4 ≤ ((q E i)^2).coeff 0 ∧ ((q E i)^2).coeff 0 ≤ 2 :=
  EnvelopeFactor.sample_second_bounds (positive E) E.decreasing _ (R_pos E _) (norm_mass E _)

theorem singular : ((law E):Measure Torus).MutuallySingular haar :=
  StageMoments.mutuallySingular_weakLimit (sep E) (F E) (sq_moments E)
    (fun i => EnvelopeFactor.factor_third_le (u_pos E i) (R_pos E i))

theorem stable {t v : ℕ} (hv : t ≤ v) {n : ℤ} (hn : |n| ≤ (D E t:ℤ)) :
    (p E v).coeff n = (p E t).coeff n := by
  induction v,hv using Nat.le_induction with
  | base => rfl
  | succ i hi ih =>
    have hd : (D E t:ℤ) ≤ D E i := by exact_mod_cast (D_strict E).monotone hi
    have h := coeff_at_translate (q E i) (within_p E i) (L_pos E i)
      (show 2*(D E i:ℤ) < L E i by linarith [gap E i, Int.natCast_nonneg (D E i)])
      0 n (hn.trans hd)
    rw [p_succ]
    simpa only [mul_zero, zero_add, (F E).normalized, mul_one, ih] using h

theorem fsCoeff_eq (t : ℕ) (n : ℤ) (hn : |n| ≤ (D E t:ℤ)) :
    fsCoeff (law E) n = ((p E t).coeff n : ℂ) := by
  apply fsCoeff_weakLimit
  filter_upwards [eventually_ge_atTop t] with i hi
  change fsCoeff (Laurent.densityMeasure _) n = _
  rw [Laurent.fsCoeff_densityMeasure (StageMoments.even_stageProduct (F E) (L E) i)
    (StageMoments.nonneg_stageProduct (F E) (L E) i), ← p_prod, stable E hi hn]

theorem nonnegative : NonnegCoefficients (law E) := by
  intro n
  have hn : |n| ≤ (D E n.natAbs:ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast (D_strict E).le_apply
  rw [fsCoeff_eq E _ _ hn]
  exact ⟨Complex.ofReal_im _,p_nonneg E _ _⟩

theorem under_envelope (k : ℕ) : blockSum (law E) k ≤ E.b k := by
  let t := 2^(k+1)
  have ht : t ≤ D E t := (D_strict E).le_apply
  calc
    _ = spectrumBlockSum (p E t) k := by
      apply Finset.sum_congr rfl
      intro n hn
      have hupper := (Finset.mem_Ico.mp (show n ∈ Finset.Ico (2^k) (2^(k+1)) from hn)).2
      have hn' : |(n:ℤ)| ≤ (D E t:ℤ) := by
        rw [abs_of_nonneg (Int.natCast_nonneg n)]
        exact_mod_cast hupper.le.trans ht
      rw [fsCoeff_eq E _ _ hn',Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (p_nonneg E _ _)]
    _ ≤ _ := block_bound E _ _

theorem nullSingleton : NullSingletonClass ((law E):Measure Torus) :=
  nullSingletonClass_of_blockSum_le _ (E.b 0) (fun k => (under_envelope E k).trans (E.decreasing (Nat.zero_le _)))

theorem nonsummable : ¬ Summable (fun j => Paper.positiveCoeff (law E) j ^ 2) :=
  Energy.not_summable_positiveCoeff_sq _ (p E) (fun i => (D E i:ℤ)) (within_p E)
    (fun i => by rw [p_prod]; exact StageMoments.even_stageProduct (F E) (L E) i)
    (fsCoeff_eq E) (fun i => by
      rw [p_prod]
      exact Energy.stageProduct_sq_growth (sep E) (fun j => (sq_moments E j).1) i)

theorem harmonic_of_forcing (b : ℕ → ℝ) (ha : Antitone b) (hb : ∀ k, 0 ≤ b k)
    (hall : ∀ ν : Measure Torus, IsProbabilityMeasure ν → NonnegCoefficients ν →
      (∀ k, blockSum ν k ≤ b k) → Summable (fun n : ℤ => ‖fsCoeff ν n‖^2)) :
    Summable (fun k : ℕ => b k / ((k:ℝ)+1)) := by
  by_contra hn
  let D : Data := ⟨b,ha,hb,hn⟩
  have hz := hall (law D) inferInstance (nonnegative D) (under_envelope D)
  apply nonsummable D
  have hi : Function.Injective (fun j : ℕ => ((j+1:ℕ):ℤ)) := by
    intro i j he
    change ((i+1:ℕ):ℤ) = ((j+1:ℕ):ℤ) at he
    exact Nat.succ.inj (Int.ofNat_inj.mp he)
  exact hz.comp_injective hi

end Holland.Counterexample.Envelope
