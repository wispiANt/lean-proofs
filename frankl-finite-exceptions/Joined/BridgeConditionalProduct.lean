module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Marginal

@[expose] public section

/-! Successive conditioning of the weighted path moment in §3.2. -/

open Finset MeasureTheory
open scoped ENNReal

namespace Diffuse

/-- A backward integration bound on adapted nonnegative factors over
independent coordinates. -/
theorem bridge_adapted_marginal (μ : ℕ → Measure ℝ) [∀ i, SigmaFinite (μ i)]
    (f : ℕ → (ℕ → ℝ) → ℝ≥0∞) (C : ℕ → ℝ≥0∞)
    (hf : ∀ i, Measurable (f i))
    (hprev : ∀ i j, i < j → ∀ w x, f i (Function.update w j x) = f i w)
    (hstep : ∀ j w, (∫⁻ x, f j (Function.update w j x) ∂μ j) ≤ C j)
    (n : ℕ) (w : ℕ → ℝ) :
    (∫⋯∫⁻_(range n), (fun w => ∏ i ∈ range n, f i w) ∂μ) w ≤ ∏ i ∈ range n, C i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hmem : n ∈ range (n+1) := mem_range.mpr n.lt_succ_self
    have hm : Measurable (fun w => ∏ i ∈ range (n+1), f i w) :=
      Finset.measurable_fun_prod _ (fun i _ => hf i)
    rw [lmarginal_erase' _ hm hmem, show (range (n+1)).erase n = range n by
      rw [range_add_one, erase_insert (notMem_range_self)]]
    have hbound (v : ℕ → ℝ) :
        (∫⁻ x, ∏ i ∈ range (n+1), f i (Function.update v n x) ∂μ n) ≤
          C n * ∏ i ∈ range n, f i v := by
      have h (x : ℝ) :
          (∏ i ∈ range (n+1), f i (Function.update v n x)) =
            (∏ i ∈ range n, f i v) * f n (Function.update v n x) := by
        rw [prod_range_succ]
        congr 1
        exact prod_congr rfl fun i hi => hprev i n (mem_range.mp hi) v x
      simp_rw [h]
      have he := lintegral_const_mul (μ := μ n) (∏ i ∈ range n, f i v)
        ((hf n).comp (measurable_update v (a := n)))
      simp only [Function.comp_def] at he
      rw [he]
      exact (mul_le_mul_right (hstep n v) _).trans_eq (mul_comm _ _)
    have hdom := lmarginal_mono (μ := μ) (s := range n) hbound w
    have hc : (∫⋯∫⁻_(range n), (fun w => C n * ∏ i ∈ range n, f i w) ∂μ) w =
        C n * (∫⋯∫⁻_(range n), (fun w => ∏ i ∈ range n, f i w) ∂μ) w := by
      unfold lmarginal
      rw [lintegral_const_mul]
      exact (Finset.measurable_fun_prod _ (fun i _ => hf i)).comp measurable_updateFinset
    rw [hc] at hdom
    exact hdom.trans (by rw [prod_range_succ, mul_comm (∏ i ∈ range n, C i) (C n)]; exact mul_le_mul_right ih _)

/-- The path exponent is controlled by the sum of the conditional
one-step exponents. -/
theorem bridge_adapted_exp_sum (μ : ℕ → Measure ℝ) [∀ i, SigmaFinite (μ i)]
    (X : ℕ → (ℕ → ℝ) → ℝ) (a : ℕ → ℝ)
    (hm : ∀ i, Measurable (X i))
    (hprev : ∀ i j, i < j → ∀ w x, X i (Function.update w j x) = X i w)
    (hstep : ∀ j w, (∫⁻ x, ENNReal.ofReal (Real.exp (X j (Function.update w j x))) ∂μ j) ≤
      ENNReal.ofReal (Real.exp (a j))) (n : ℕ) (w : ℕ → ℝ) :
    (∫⋯∫⁻_(range n), (fun w => ENNReal.ofReal (Real.exp (∑ i ∈ range n, X i w))) ∂μ) w ≤
      ENNReal.ofReal (Real.exp (∑ i ∈ range n, a i)) := by
  have he (u : ℕ → ℝ) :
      ENNReal.ofReal (Real.exp (∑ i ∈ range n, u i)) =
        ∏ i ∈ range n, ENNReal.ofReal (Real.exp (u i)) := by
    rw [Real.exp_sum, ENNReal.ofReal_prod_of_nonneg]
    exact fun _ _ => Real.exp_nonneg _
  simp_rw [he]
  exact bridge_adapted_marginal μ _ _ (fun i => Real.continuous_exp.measurable.comp (hm i) |>.ennreal_ofReal)
    (fun i j hij w x => congrArg (fun t => ENNReal.ofReal (Real.exp t)) (hprev i j hij w x)) hstep n w

/-- A backward integration bound on adapted nonnegative factors over
independent coordinates. -/
theorem bridge_adapted_marginal_embed (μ : ℕ → Measure ℝ) [∀ i, SigmaFinite (μ i)]
    (e : ℕ → ℕ) (he : Function.Injective e)
    (f : ℕ → (ℕ → ℝ) → ℝ≥0∞) (C : ℕ → ℝ≥0∞)
    (hf : ∀ i, Measurable (f i))
    (hprev : ∀ i j, i < j → ∀ w x, f i (Function.update w (e j) x) = f i w)
    (hstep : ∀ j w, (∫⁻ x, f j (Function.update w (e j) x) ∂μ (e j)) ≤ C j)
    (n : ℕ) (w : ℕ → ℝ) :
    (∫⋯∫⁻_((range n).image e), (fun w => ∏ i ∈ range n, f i w) ∂μ) w ≤ ∏ i ∈ range n, C i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hmem : e n ∈ (range (n+1)).image e := mem_image_of_mem e (mem_range.mpr n.lt_succ_self)
    have hnot : e n ∉ (range n).image e := by
      rintro h
      obtain ⟨j,hj,heq⟩ := mem_image.mp h
      exact notMem_range_self (he heq ▸ hj)
    have hm : Measurable (fun w => ∏ i ∈ range (n+1), f i w) :=
      Finset.measurable_fun_prod _ (fun i _ => hf i)
    rw [lmarginal_erase' _ hm hmem, show ((range (n+1)).image e).erase (e n) = (range n).image e by
      rw [range_add_one, image_insert, erase_insert hnot]]
    have hbound (v : ℕ → ℝ) :
        (∫⁻ x, ∏ i ∈ range (n+1), f i (Function.update v (e n) x) ∂μ (e n)) ≤
          C n * ∏ i ∈ range n, f i v := by
      have h (x : ℝ) :
          (∏ i ∈ range (n+1), f i (Function.update v (e n) x)) =
            (∏ i ∈ range n, f i v) * f n (Function.update v (e n) x) := by
        rw [prod_range_succ]
        congr 1
        exact prod_congr rfl fun i hi => hprev i n (mem_range.mp hi) v x
      simp_rw [h]
      have heq := lintegral_const_mul (μ := μ (e n)) (∏ i ∈ range n, f i v)
        ((hf n).comp (measurable_update v (a := e n)))
      simp only [Function.comp_def] at heq
      rw [heq]
      exact (mul_le_mul_right (hstep n v) _).trans_eq (mul_comm _ _)
    have hdom := lmarginal_mono (μ := μ) (s := (range n).image e) hbound w
    have hc : (∫⋯∫⁻_((range n).image e), (fun w => C n * ∏ i ∈ range n, f i w) ∂μ) w =
        C n * (∫⋯∫⁻_((range n).image e), (fun w => ∏ i ∈ range n, f i w) ∂μ) w := by
      unfold lmarginal
      rw [lintegral_const_mul]
      exact (Finset.measurable_fun_prod _ (fun i _ => hf i)).comp measurable_updateFinset
    rw [hc] at hdom
    exact hdom.trans (by rw [prod_range_succ, mul_comm (∏ i ∈ range n, C i) (C n)]; exact mul_le_mul_right ih _)

/-- The path exponent is controlled by the sum of the conditional
one-step exponents. -/
theorem bridge_adapted_exp_sum_embed (μ : ℕ → Measure ℝ) [∀ i, SigmaFinite (μ i)]
    (e : ℕ → ℕ) (he : Function.Injective e)
    (X : ℕ → (ℕ → ℝ) → ℝ) (a : ℕ → ℝ)
    (hm : ∀ i, Measurable (X i))
    (hprev : ∀ i j, i < j → ∀ w x, X i (Function.update w (e j) x) = X i w)
    (hstep : ∀ j w, (∫⁻ x, ENNReal.ofReal (Real.exp (X j (Function.update w (e j) x))) ∂μ (e j)) ≤
      ENNReal.ofReal (Real.exp (a j))) (n : ℕ) (w : ℕ → ℝ) :
    (∫⋯∫⁻_((range n).image e), (fun w => ENNReal.ofReal (Real.exp (∑ i ∈ range n, X i w))) ∂μ) w ≤
      ENNReal.ofReal (Real.exp (∑ i ∈ range n, a i)) := by
  have hexp (u : ℕ → ℝ) :
      ENNReal.ofReal (Real.exp (∑ i ∈ range n, u i)) =
        ∏ i ∈ range n, ENNReal.ofReal (Real.exp (u i)) := by
    rw [Real.exp_sum, ENNReal.ofReal_prod_of_nonneg]
    exact fun _ _ => Real.exp_nonneg _
  simp_rw [hexp]
  exact bridge_adapted_marginal_embed μ e he _ _ (fun i => Real.continuous_exp.measurable.comp (hm i) |>.ennreal_ofReal)
    (fun i j hij w x => congrArg (fun t => ENNReal.ofReal (Real.exp t)) (hprev i j hij w x)) hstep n w


end Diffuse
