module

public import FixedProof.LastTools.Indep
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real

@[expose] public section

/-!
# Positivity of a small ball for sums of independent small vectors (Lemma 23)

Proof by characteristic functions: `exp (-l|x|²/2)` is the mean of `exp (i√l ⟨g, x⟩)` over a Gaussian vector `g`.
-/

open Finset MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

set_option linter.unusedSectionVars false

namespace LastTools

lemma norm_exp_I_sub_le (a : ℝ) :
    ‖Complex.exp (a * Complex.I) - (1 + a * Complex.I - (a : ℂ) ^ 2 / 2)‖ ≤ 4 * |a| ^ 3 := by
  have hn : ‖(a : ℂ) * Complex.I‖ = |a| := by simp
  rcases le_or_gt |a| 1 with h | h
  · have := Complex.exp_bound (x := a * Complex.I) (by rw [hn]; exact h) (n := 3) (by norm_num)
    rw [hn] at this
    have e : ∑ m ∈ range 3, ((a : ℂ) * Complex.I) ^ m / m.factorial =
        1 + a * Complex.I - (a : ℂ) ^ 2 / 2 := by
      simp [sum_range_succ, mul_pow, Nat.factorial]; ring
    rw [e] at this
    refine this.trans ?_
    norm_num [Nat.factorial]
    nlinarith [pow_nonneg (abs_nonneg a) 3]
  · have h1 : ‖Complex.exp (a * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I a
    have h2 : ‖(a : ℂ) ^ 2 / 2‖ = |a| ^ 2 / 2 := by simp
    calc _ ≤ ‖Complex.exp (a * Complex.I)‖ + (‖(1 : ℂ) + a * Complex.I‖ + ‖(a : ℂ) ^ 2 / 2‖) :=
          (norm_sub_le _ _).trans (add_le_add_right (norm_sub_le _ _) _)
      _ ≤ 1 + ((1 + |a|) + |a| ^ 2 / 2) := by
          rw [h1, h2]
          have := norm_add_le (1 : ℂ) (a * Complex.I)
          rw [hn, norm_one] at this; linarith
      _ ≤ _ := by nlinarith [mul_pos (by linarith : 0 < |a|) (by linarith : 0 < |a|),
          mul_nonneg (sq_nonneg |a|) (by linarith : 0 ≤ |a| - 1)]

lemma abs_exp_neg_sub_le {x : ℝ} (hx : 0 ≤ x) : |Real.exp (-x) - (1 - x)| ≤ x ^ 2 := by
  rcases le_or_gt x 1 with h | h
  · have := Real.abs_exp_sub_one_sub_id_le (x := -x) (by rwa [abs_neg, abs_of_nonneg hx])
    rw [neg_sq] at this
    rwa [show Real.exp (-x) - (1 - x) = Real.exp (-x) - 1 - -x by ring]
  · have h1 := Real.one_sub_le_exp_neg x
    have h2 := Real.exp_le_one_iff.2 (neg_nonpos.2 hx)
    rw [abs_of_nonneg (by linarith)]; nlinarith

lemma norm_prod_sub_prod_le' {ι : Type*} (s : Finset ι) (f g : ι → ℂ) (hf : ∀ i ∈ s, ‖f i‖ ≤ 1)
    (hg : ∀ i ∈ s, ‖g i‖ ≤ 1) : ‖∏ i ∈ s, f i - ∏ i ∈ s, g i‖ ≤ ∑ i ∈ s, ‖f i - g i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ih := ih (fun i hi => hf i (mem_insert_of_mem hi)) fun i hi => hg i (mem_insert_of_mem hi)
    rw [prod_insert ha, prod_insert ha, sum_insert ha]
    have hP : ‖∏ i ∈ s, f i‖ ≤ 1 := by
      rw [norm_prod]; exact prod_le_one₀ (fun _ _ => norm_nonneg _) fun i hi =>
        hf i (mem_insert_of_mem hi)
    calc _ = ‖(f a - g a) * ∏ i ∈ s, f i + g a * (∏ i ∈ s, f i - ∏ i ∈ s, g i)‖ := by congr 1; ring
      _ ≤ ‖f a - g a‖ * ‖∏ i ∈ s, f i‖ + ‖g a‖ * ‖∏ i ∈ s, f i - ∏ i ∈ s, g i‖ := by
          rw [← norm_mul, ← norm_mul]; exact norm_add_le _ _
      _ ≤ ‖f a - g a‖ * 1 + 1 * ∑ i ∈ s, ‖f i - g i‖ := by
          have := hg a (mem_insert_self _ _)
          gcongr
      _ = _ := by ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*} [∀ i, Fintype (Ω i)]
  {p : ∀ i, Ω i → ℝ}

/-- The characteristic function of a sum of independent centred scalars. -/
lemma charFun_close (hp : IsProb p) {a : ∀ i, Ω i → ℝ} (ha : ∀ i, cmean (p i) (a i) = 0) {T : ℝ}
    (hT : ∀ i x, |a i x| ≤ T) {Q : ℝ} (hQ : ∑ i, cmean (p i) (fun x => a i x ^ 2) = Q) :
    ‖(∑ ω : ∀ i, Ω i, ((∏ i, p i (ω i) : ℝ) : ℂ) * Complex.exp ((∑ i, a i (ω i) : ℝ) * Complex.I)) -
      (Real.exp (-(Q / 2)) : ℂ)‖ ≤ 4 * T * Q + T ^ 2 * Q := by
  have h1 : (∑ ω : ∀ i, Ω i, ((∏ i, p i (ω i) : ℝ) : ℂ) *
      Complex.exp ((∑ i, a i (ω i) : ℝ) * Complex.I)) =
      ∏ i, ∑ x, (p i x : ℂ) * Complex.exp (a i x * Complex.I) := by
    rw [prod_univ_sum, Fintype.piFinset_univ]
    refine sum_congr rfl fun ω _ => ?_
    rw [prod_mul_distrib, ← Complex.exp_sum, ← sum_mul]; push_cast; rfl
  have h2 : (Real.exp (-(Q / 2)) : ℂ) =
      ∏ i, (Real.exp (-(cmean (p i) (fun x => a i x ^ 2) / 2)) : ℂ) := by
    rw [← Complex.ofReal_prod, ← Real.exp_sum, sum_neg_distrib, ← sum_div, hQ]
  have hq : ∀ i, 0 ≤ cmean (p i) (fun x => a i x ^ 2) := fun i =>
    sum_nonneg fun x _ => mul_nonneg (hp.nonneg i x) (sq_nonneg _)
  have hone : ∀ i, ∑ x, (p i x : ℂ) = 1 := fun i => by
    rw [← Complex.ofReal_sum, hp.sum_one]; simp
  rw [h1, h2]
  refine (norm_prod_sub_prod_le' _ _ _ (fun i _ => ?_) fun i _ => ?_).trans ?_
  · refine (norm_sum_le _ _).trans ?_
    rw [← hp.sum_one i]
    refine sum_le_sum fun x _ => ?_
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (hp.nonneg i x)]
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    linarith [hq i]
  · rw [← hQ, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    set q := cmean (p i) (fun x => a i x ^ 2) with hqd
    have e : (∑ x, (p i x : ℂ) * Complex.exp (a i x * Complex.I)) - (Real.exp (-(q / 2)) : ℂ) =
        (∑ x, (p i x : ℂ) * (Complex.exp (a i x * Complex.I) -
          (1 + a i x * Complex.I - (a i x : ℂ) ^ 2 / 2))) -
        ((Real.exp (-(q / 2)) - (1 - q / 2) : ℝ) : ℂ) := by
      have e1 : ∑ x, (p i x : ℂ) * (1 + a i x * Complex.I - (a i x : ℂ) ^ 2 / 2) =
          ((1 - q / 2 : ℝ) : ℂ) := by
        have e2 : ∀ x, (p i x : ℂ) * (1 + a i x * Complex.I - (a i x : ℂ) ^ 2 / 2) =
            p i x + ((p i x * a i x : ℝ) : ℂ) * Complex.I - ((p i x * a i x ^ 2 : ℝ) : ℂ) / 2 :=
          fun x => by push_cast; ring
        simp only [e2]
        rw [sum_sub_distrib, sum_add_distrib, hone, ← sum_mul, ← sum_div, ← Complex.ofReal_sum,
          ← Complex.ofReal_sum]
        have := ha i; rw [cmean] at this
        rw [this, hqd, cmean]; push_cast; ring
      simp only [mul_sub]
      rw [sum_sub_distrib, sum_sub_distrib, ← sum_sub_distrib (s := univ)
        (f := fun x => (p i x : ℂ) * (1 + a i x * Complex.I))]
      simp only [← mul_sub]
      rw [e1]; push_cast; ring
    rw [e]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_sum_le _ _).trans ?_
      rw [hqd, cmean, mul_sum]
      refine sum_le_sum fun x _ => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hp.nonneg i x)]
      calc _ ≤ p i x * (4 * |a i x| ^ 3) :=
            mul_le_mul_of_nonneg_left (norm_exp_I_sub_le _) (hp.nonneg i x)
        _ = 4 * |a i x| * (p i x * a i x ^ 2) := by rw [← sq_abs (a i x)]; ring
        _ ≤ _ := by
            have := mul_nonneg (hp.nonneg i x) (sq_nonneg (a i x))
            have := hT i x
            gcongr
    · rw [Complex.norm_real, Real.norm_eq_abs]
      refine (abs_exp_neg_sub_le (by linarith [hq i])).trans ?_
      have hqT : q ≤ T ^ 2 := by
        rw [hqd, cmean, ← mul_one (T ^ 2), ← hp.sum_one i, mul_sum]
        refine sum_le_sum fun x _ => ?_
        rw [mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (hp.nonneg i x)
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hT i x) 2
      nlinarith [hq i]

/-! ### Gaussian vectors -/

variable {κ : Type*} [Fintype κ]

/-- The law of a vector of independent standard normal variables. -/
noncomputable abbrev gvec (κ : Type*) [Fintype κ] : Measure (κ → ℝ) :=
  Measure.pi fun _ => gaussianReal 0 1

lemma gvec_char (t : κ → ℝ) : ∫ g : κ → ℝ, Complex.exp ((∑ j, g j * t j : ℝ) * Complex.I) ∂gvec κ =
    (Real.exp (-((∑ j, t j ^ 2) / 2)) : ℂ) := by
  have h1 : ∀ g : κ → ℝ, Complex.exp ((∑ j, g j * t j : ℝ) * Complex.I) =
      ∏ j, Complex.exp (t j * g j * Complex.I) := fun g => by
    rw [← Complex.exp_sum, ← sum_mul]; push_cast
    congr 2; exact sum_congr rfl fun j _ => mul_comm _ _
  simp only [h1]
  rw [integral_fintype_prod_eq_prod fun j (x : ℝ) => Complex.exp (t j * x * Complex.I)]
  have h2 : ∀ j, ∫ x : ℝ, Complex.exp (t j * x * Complex.I) ∂gaussianReal 0 1 =
      Complex.exp (-(t j : ℂ) ^ 2 / 2) := fun j => by
    rw [← charFun_apply_real, charFun_gaussianReal]; congr 1; simp; ring
  simp only [h2]
  rw [← Complex.exp_sum]; push_cast
  congr 1; rw [← sum_div, sum_neg_distrib]; ring

lemma gauss_sq {a : ℝ} (ha : 0 ≤ a) :
    ∫ x : ℝ, Real.exp (-(a * x ^ 2 / 2)) ∂gaussianReal 0 1 = (√(1 + a))⁻¹ := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have h : ∀ x : ℝ, gaussianPDFReal 0 1 x • Real.exp (-(a * x ^ 2 / 2)) =
      (√(2 * Real.pi))⁻¹ * Real.exp (-((1 + a) / 2) * x ^ 2) := fun x => by
    rw [gaussianPDFReal, smul_eq_mul, mul_assoc, ← Real.exp_add]
    norm_num; left; ring
  simp only [h]
  rw [integral_const_mul, integral_gaussian, ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity),
    ← Real.sqrt_inv]
  congr 1; field_simp

lemma gvec_sq {a : ℝ} (ha : 0 ≤ a) :
    ∫ g : κ → ℝ, Real.exp (-(a * ∑ j, g j ^ 2) / 2) ∂gvec κ = (√(1 + a))⁻¹ ^ Fintype.card κ := by
  have h1 : ∀ g : κ → ℝ, Real.exp (-(a * ∑ j, g j ^ 2) / 2) =
      ∏ j, Real.exp (-(a * g j ^ 2 / 2)) := fun g => by
    rw [← Real.exp_sum, sum_neg_distrib, ← sum_div, ← mul_sum]; congr 1; ring
  simp only [h1]
  rw [integral_fintype_prod_eq_pow (ι := κ) fun x : ℝ => Real.exp (-(a * x ^ 2 / 2)), gauss_sq ha]

lemma integrable_pow4 : Integrable (fun x : ℝ => x ^ 4) (gaussianReal 0 1) := by
  have h : MemLp (fun x : ℝ => x) 4 (gaussianReal 0 1) := memLp_id_gaussianReal 4
  have := h.integrable_norm_pow (by norm_num)
  refine this.congr (Filter.Eventually.of_forall fun x => ?_)
  change ‖x‖ ^ 4 = x ^ 4
  rw [Real.norm_eq_abs, Even.pow_abs (by decide : Even 4)]

lemma integrable_gvec_pow4 : Integrable (fun g : κ → ℝ => (∑ j, g j ^ 2) ^ 2) (gvec κ) := by
  have h2 : ∀ j ∈ (univ : Finset κ), Integrable (fun g : κ → ℝ => g j ^ 4) (gvec κ) := fun j _ =>
    integrable_comp_eval (X := fun _ : κ => ℝ) (μ := fun _ : κ => gaussianReal 0 1) (i := j)
      (f := fun x : ℝ => x ^ 4) integrable_pow4
  have h : Integrable (fun g : κ → ℝ => (Fintype.card κ : ℝ) * ∑ j, g j ^ 4) (gvec κ) :=
    (integrable_finsetSum _ h2).const_mul _
  refine h.mono' (Continuous.aestronglyMeasurable (by fun_prop)) (Filter.Eventually.of_forall fun g => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun j => g j ^ 2)
  simpa [← pow_mul] using this

end LastTools
