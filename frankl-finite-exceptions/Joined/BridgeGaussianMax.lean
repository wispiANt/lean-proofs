module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Integration
public import Joined.BridgeMartingaleMax

@[expose] public section

/-! The maximal tail of a Gaussian walk and its centered bridge. -/

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

noncomputable section

namespace Diffuse

set_option maxHeartbeats 800000 in
theorem bridge_gaussian_walk_upper {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ) (hXmeas : ∀ i, Measurable (X i)) (hX : ∀ i, HasLaw (X i) (gaussianReal 0 1) μ)
    (hind : iIndepFun X μ) (n : ℕ) (x : ℝ) (hx : 0 < x) :
    μ {w | ∃ j ≤ n, x ≤ ∑ i ∈ range (j+1), X i w} ≤
      ENNReal.ofReal (Real.exp (-(x^2/(2*(n+1))))) := by
  let t := x/((n : ℝ)+1)
  let Y (i : ℕ) (w : Ω) := Real.exp (t*X i w - t^2/2)
  let P (j : ℕ) (w : Ω) := ∏ i ∈ range (j+1), Y i w
  have hmeas (i : ℕ) : StronglyMeasurable (Y i) := by
    exact (Real.continuous_exp.measurable.comp (((hXmeas i).const_mul t).sub_const (t^2/2))).stronglyMeasurable
  have hyi : iIndepFun Y μ :=
    hind.comp (fun _ z => Real.exp (t*z-t^2/2)) (fun _ => by fun_prop)
  have hY (i : ℕ) : ∫ w, Y i w ∂μ = 1 := by
    have he (w : Ω) : Y i w = Real.exp (-(t^2/2))*Real.exp (t*X i w) := by
      change Real.exp (t*X i w-t^2/2) = _
      rw [← Real.exp_add]
      exact congrArg Real.exp (by ring)
    simp_rw [he,integral_const_mul]
    change Real.exp (-(t^2/2))*mgf (X i) μ t = 1
    have hm : mgf (X i) μ t = Real.exp (t^2/2) := by
      simpa only [zero_mul,zero_add,NNReal.coe_one,one_mul] using mgf_gaussianReal (hX i) t
    rw [hm,← Real.exp_add,neg_add_cancel,Real.exp_zero]
  have hmp (j : ℕ) : ∫ w, P j w ∂μ = 1 := by
    have hm := hyi.precomp (g := fun i : Fin (j+1) => i.val) Fin.val_injective
    have hs := hm.integral_fun_prod_eq_prod_integral (fun i => (hmeas i.val).aestronglyMeasurable)
    simp_rw [hY,prod_const_one] at hs
    have he (w : Ω) : (∏ i : Fin (j+1), Y i.val w) = P j w :=
      Fin.prod_univ_eq_prod_range (fun i => Y i w) (j+1)
    simpa only [he] using hs
  have hM := bridge_independent_product_martingale μ Y hmeas hyi hY
    (fun j => integrable_of_integral_eq_one (hmp j))
  let b := Real.exp (t*x - ((n:ℝ)+1)*t^2/2)
  let bNN : ℝ≥0 := ⟨b,Real.exp_nonneg _⟩
  have hb : 0 < bNN := Real.exp_pos _
  have ht : 0 < t := by dsimp [t]; positivity
  have hnonneg : 0 ≤ P := fun j w => prod_nonneg fun i _ => Real.exp_nonneg _
  have hset : {w | ∃ j ≤ n, x ≤ ∑ i ∈ range (j+1), X i w} ⊆
      {w | ∃ j ≤ n, (bNN : ℝ) ≤ P j w} := by
    rintro w ⟨j,hj,hw⟩
    refine ⟨j,hj,?_⟩
    change b ≤ ∏ i ∈ range (j+1), Real.exp (t*X i w-t^2/2)
    rw [← Real.exp_sum, sum_sub_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
    apply Real.exp_le_exp.mpr
    have hj' : (j : ℝ) ≤ n := by exact_mod_cast hj
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_left hw ht.le,
      mul_le_mul_of_nonneg_right hj' (sq_nonneg t)]
  refine (measure_mono hset).trans ((bridge_martingale_crossing μ _ P hM hnonneg n (hmp n) bNN hb).trans_eq ?_)
  have he : t*x - ((n:ℝ)+1)*t^2/2 = x^2/(2*((n:ℝ)+1)) := by
    dsimp [t]
    field_simp
    ring
  rw [← ENNReal.ofReal_coe_nnreal]
  change (ENNReal.ofReal b)⁻¹ = _
  rw [← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← Real.exp_neg,he]

set_option maxHeartbeats 1200000 in
/-- A two-sided maximal estimate for the independent Gaussian walk. -/
theorem bridge_gaussian_walk_absolute {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ) (hXmeas : ∀ i, Measurable (X i)) (hX : ∀ i, HasLaw (X i) (gaussianReal 0 1) μ)
    (hind : iIndepFun X μ) (n : ℕ) (x : ℝ) (hx : 0 < x) :
    μ {w | ∃ j ≤ n, x ≤ |∑ i ∈ range (j+1), X i w|} ≤
      ENNReal.ofReal (2*Real.exp (-(x^2/(2*(n+1))))) := by
  let Y (i : ℕ) (w : Ω) := -X i w
  have hY (i : ℕ) : HasLaw (Y i) (gaussianReal 0 1) μ := by
    change HasLaw (-X i) (gaussianReal 0 1) μ
    have h := gaussianReal_neg (hX i)
    norm_num at h
    exact h
  have hy := hind.comp (fun _ (v : ℝ) => -v) (fun _ => measurable_neg)
  have h₁ := bridge_gaussian_walk_upper μ X hXmeas hX hind n x hx
  have h₂ := bridge_gaussian_walk_upper μ Y (fun i => (hXmeas i).neg) hY hy n x hx
  have hset : {w | ∃ j ≤ n, x ≤ |∑ i ∈ range (j+1), X i w|} ⊆
      {w | ∃ j ≤ n, x ≤ ∑ i ∈ range (j+1), X i w} ∪
        {w | ∃ j ≤ n, x ≤ ∑ i ∈ range (j+1), Y i w} := by
    rintro w ⟨j,hj,hw⟩
    rw [abs_eq_max_neg,le_max_iff] at hw
    rcases hw with h|h
    · exact Or.inl ⟨j,hj,h⟩
    · exact Or.inr ⟨j,hj,by simpa only [Y,sum_neg_distrib] using h⟩
  refine (measure_mono hset).trans ((measure_union_le _ _).trans ((add_le_add h₁ h₂).trans_eq ?_))
  rw [← ENNReal.ofReal_add (Real.exp_nonneg _) (Real.exp_nonneg _)]
  congr 1
  ring

end Diffuse
