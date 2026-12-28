module

public import Joined.OddSliceGaussian
public import Joined.SmoothPartsTransfer
public import Joined.Tree.GaussianCurvatureTest

@[expose] public section

open Finset Window MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

namespace WindowTree

private theorem primitive_normal_test (c : ℝ) (hc : 0 ≤ c) :
    ∃ A : ℝ, A = 4*c+2 ∧ 0 < A ∧
      SmoothTest (fun x => originPrimitive (curvaturePhi c) x / A) ∧
      Function.Odd (fun x => originPrimitive (curvaturePhi c) x / A) ∧
      LipschitzWith 1 (fun x => originPrimitive (curvaturePhi c) x / A) := by
  let A := 4*c+2
  have hA : 0 < A := by dsimp [A]; linarith
  let f := fun x => originPrimitive (curvaturePhi c) x / A
  obtain ⟨f₂,f₃,h⟩ := gaussian_curvature_primitive_derivatives c hc
  have hf : SmoothTest f := by
    refine ⟨fun x => curvaturePhi c x/A, fun x => f₂ x/A, fun x => f₃ x/A, ?_⟩
    intro x
    obtain ⟨h₁,h₂,h₃,hb₂,hb₃⟩ := h x
    refine ⟨h₁.div_const A,h₂.div_const A,h₃.div_const A,?_,?_⟩
    · rw [abs_div, abs_of_pos hA, div_le_one hA]
      exact hb₂.trans (by dsimp [A]; linarith)
    · rw [abs_div, abs_of_pos hA, div_le_one hA]
      exact hb₃.trans (by dsimp [A]; linarith)
  have hof : Function.Odd f := by
    intro x
    simp only [f, originPrimitive_even_to_odd _ (show ∀ y, curvaturePhi c (-y) = curvaturePhi c y by
      simp [curvaturePhi]), neg_div]
  refine ⟨A,rfl,hA,hf,hof,?_⟩
  have hd (x : ℝ) : HasDerivAt f (curvaturePhi c x/A) x := (h x).1.div_const A
  apply lipschitzWith_of_nnNorm_deriv_le (fun x => (hd x).differentiableAt)
  intro x
  rw [(hd x).deriv]
  change ‖curvaturePhi c x/A‖ ≤ (1 : ℝ)
  rw [norm_div, Real.norm_of_nonneg (show 0 ≤ curvaturePhi c x from (Real.exp_pos _).le),
    Real.norm_of_nonneg hA.le, div_le_one hA]
  linarith [show curvaturePhi c x ≤ 1 from sub_nonneg.mp (gaussian_curvature_one_sub c hc x).1]

private theorem gaussianMean_odd (σ : ℝ) (f : ℝ → ℝ) (hf : Continuous f) (ho : Function.Odd f) :
    gaussianMean σ f = 0 := by
  let h := fun z => f (σ*z)
  have hm := integral_map (μ := gaussianReal 0 1) (f := h)
    (show AEMeasurable (fun z : ℝ => -z) (gaussianReal 0 1) by fun_prop)
    (show Continuous h by dsimp [h]; fun_prop).aestronglyMeasurable
  rw [gaussianReal_map_neg, neg_zero] at hm
  have he (z : ℝ) : h (-z) = -h z := by dsimp [h]; rw [mul_neg,ho]
  simp only [he, integral_neg] at hm
  unfold gaussianMean
  change (∫ z, h z ∂gaussianReal 0 1) = 0
  linarith only [hm]

/-- Apply §2.12 to the odd primitive used in §24.6(d). The comparison
normal has zero expectation, and the finite sampling error keeps the
third absolute coefficient moment and the finite-population variance. -/
theorem gaussian_curvature_odd_slice (c : ℝ) (hc : 0 ≤ c) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n k : ℕ), k ≤ n → ∀ b : Fin n → ℝ, Centered b →
      |expectation (slice n k) (fun X => originPrimitive (curvaturePhi c) (score b X))| ≤
        C * (((min k (n-k) : ℕ) : ℝ)/n * (∑ i, |b i|^3) +
          sliceVariance k (score b)/n) := by
  obtain ⟨A,_,hA,hf,hof,_⟩ := primitive_normal_test c hc
  let f := fun x => originPrimitive (curvaturePhi c) x / A
  obtain ⟨C,hC,hodd⟩ := Window.Pairs.odd_smooth_slice_mean
  refine ⟨A*C, mul_pos hA hC, ?_⟩
  intro n k hk b hb
  have he := hodd n k hk b hb f hf hof
  have hscale : expectation (slice n k) (fun X => f (score b X)) =
      expectation (slice n k) (fun X => originPrimitive (curvaturePhi c) (score b X))/A := by
    simp only [f, expectation, ← sum_div, div_right_comm]
  rw [hscale, abs_div, abs_of_pos hA, div_le_iff₀ hA] at he
  exact he.trans_eq (by ring)


/-- The odd-test normal replacement works for the complete central
score, a sum of independent samples on the two parts. The statement
covers any fixed number of parts. -/
theorem gaussian_curvature_odd_parts (c : ℝ) (hc : 0 ≤ c) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) (n k : Fin q → ℕ),
      (∀ i, k i ≤ n i) → ∀ (b : (i : Fin q) → Fin (n i) → ℝ),
      (∀ i, Centered (b i)) →
      |expectation (Fintype.piFinset (fun i => slice (n i) (k i)))
        (fun X => originPrimitive (curvaturePhi c) (∑ i, score (b i) (X i)))| ≤
        C * (∑ i, (((min (k i) (n i-k i) : ℕ) : ℝ)/n i * (∑ j, |b i j|^3) +
          sliceVariance (k i) (score (b i))/n i)) := by
  obtain ⟨A,_,hA,hf,ho,hLip⟩ := primitive_normal_test c hc
  let f := fun x => originPrimitive (curvaturePhi c) x/A
  obtain ⟨C,hC,hparts⟩ := Window.Pairs.conditional_smooth_parts_transfer
  refine ⟨A*C,mul_pos hA hC,?_⟩
  intro q n k hk b hb
  let V := ∑ i, sliceVariance (k i) (score (b i))
  have hV : 0 ≤ V := by
    dsimp [V]
    exact sum_nonneg (fun i _ => by dsimp [sliceVariance,expectation]; positivity)
  have he := hparts q n k hk b hb f hf hLip 0 0 (Real.sqrt V) (Real.sqrt_nonneg _)
  simp only [zero_add, sub_zero, sub_self, abs_zero, add_zero,
    Real.sq_sqrt hV, gaussianMean_odd _ f hLip.continuous ho] at he
  have hEm : expectation (Fintype.piFinset (fun i => slice (n i) (k i)))
      (fun X => f (∑ i, score (b i) (X i))) =
      expectation (Fintype.piFinset (fun i => slice (n i) (k i)))
        (fun X => originPrimitive (curvaturePhi c) (∑ i, score (b i) (X i)))/A := by
    simp only [f, expectation, ← sum_div, div_right_comm]
  change |expectation (Fintype.piFinset (fun i => slice (n i) (k i))) (fun X => f (∑ i, score (b i) (X i)))| ≤
    C*(∑ i, (((min (k i) (n i-k i) : ℕ) : ℝ)/n i * (∑ j, |b i j|^3) +
        sliceVariance (k i) (score (b i))/n i)) + |V-V|/2 at he
  rw [hEm, abs_div, abs_of_pos hA, div_le_iff₀ hA] at he
  simp only [sub_self, abs_zero, zero_div, add_zero] at he
  exact he.trans_eq (by ring)


/-- Uniform odd Gaussian comparison for curvature parameters in a
fixed bounded interval. -/
theorem gaussian_curvature_uniform_odd_parts (cMax : ℝ) (hcMax : 0 ≤ cMax) :
    ∃ C : ℝ, 0 < C ∧ ∀ (c : ℝ), 0 ≤ c → c ≤ cMax → ∀ (q : ℕ) (n k : Fin q → ℕ),
      (∀ i, k i ≤ n i) → ∀ (b : (i : Fin q) → Fin (n i) → ℝ),
      (∀ i, Centered (b i)) →
      |expectation (Fintype.piFinset (fun i => slice (n i) (k i)))
        (fun X => originPrimitive (curvaturePhi c) (∑ i, score (b i) (X i)))| ≤
        C * (∑ i, (((min (k i) (n i-k i) : ℕ) : ℝ)/n i * (∑ j, |b i j|^3) +
          sliceVariance (k i) (score (b i))/n i)) := by
  obtain ⟨C,hC,hparts⟩ := Window.Pairs.conditional_smooth_parts_transfer
  refine ⟨(4*cMax+2)*C,mul_pos (by linarith) hC,?_⟩
  intro c hc hcM q n k hk b hb
  obtain ⟨A,hAeq,hA,hf,ho,hLip⟩ := primitive_normal_test c hc
  let f := fun x => originPrimitive (curvaturePhi c) x/A
  let V := ∑ i, sliceVariance (k i) (score (b i))
  have hV : 0 ≤ V := by
    dsimp [V]
    exact sum_nonneg (fun i _ => by dsimp [sliceVariance,expectation]; positivity)
  have he := hparts q n k hk b hb f hf hLip 0 0 (Real.sqrt V) (Real.sqrt_nonneg _)
  simp only [zero_add, sub_zero, sub_self, abs_zero, add_zero,
    Real.sq_sqrt hV, gaussianMean_odd _ f hLip.continuous ho] at he
  have hEm : expectation (Fintype.piFinset (fun i => slice (n i) (k i)))
      (fun X => f (∑ i, score (b i) (X i))) =
      expectation (Fintype.piFinset (fun i => slice (n i) (k i)))
        (fun X => originPrimitive (curvaturePhi c) (∑ i, score (b i) (X i)))/A := by
    simp only [f, expectation, ← sum_div, div_right_comm]
  change |expectation (Fintype.piFinset (fun i => slice (n i) (k i))) (fun X => f (∑ i, score (b i) (X i)))| ≤
    C*(∑ i, (((min (k i) (n i-k i) : ℕ) : ℝ)/n i * (∑ j, |b i j|^3) +
        sliceVariance (k i) (score (b i))/n i)) + |V-V|/2 at he
  rw [hEm, abs_div, abs_of_pos hA, div_le_iff₀ hA] at he
  simp only [sub_self, abs_zero, zero_div, add_zero] at he
  refine he.trans ((mul_le_mul_of_nonneg_left (show A ≤ 4*cMax+2 by linarith only [hAeq,hcM])
    (mul_nonneg hC.le (sum_nonneg fun i _ => by dsimp [sliceVariance,expectation]; positivity))).trans_eq ?_)
  ring


/-- Rescale the three derivative bounds of a localized test before
using the conditional comparison on the independent free parts.
The mean and variance changes are charged separately as in §24.6(2). -/
theorem curvature_conditional_parts (f f₁ f₂ f₃ : ℝ → ℝ) (A : ℝ) (hA : 0 < A)
    (hderiv : ∀ x, HasDerivAt f (f₁ x) x ∧ HasDerivAt f₁ (f₂ x) x ∧ HasDerivAt f₂ (f₃ x) x)
    (hbounds : ∀ x, |f₁ x| ≤ A ∧ |f₂ x| ≤ A ∧ |f₃ x| ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) (n k : Fin q → ℕ),
      (∀ i, k i ≤ n i) → ∀ (b : (i : Fin q) → Fin (n i) → ℝ),
      (∀ i, Centered (b i)) → ∀ μ ν τ : ℝ, 0 ≤ τ →
      let V := fun i => sliceVariance (k i) (score (b i))
      |expectation (Fintype.piFinset (fun i => slice (n i) (k i)))
        (fun X => f (μ+∑ i, score (b i) (X i))) -
          gaussianMean τ (fun x => f (ν+x))| ≤
        C*(∑ i, (((min (k i) (n i-k i) : ℕ) : ℝ)/n i * (∑ j, |b i j|^3) + V i/n i)) +
          A*(|μ-ν|+|(∑ i, V i)-τ^2|/2) := by
  let F := fun x => f x / A
  have hF : SmoothTest F := by
    refine ⟨fun x => f₁ x/A, fun x => f₂ x/A, fun x => f₃ x/A, ?_⟩
    intro x
    obtain ⟨hd₁,hd₂,hd₃⟩ := hderiv x
    refine ⟨hd₁.div_const A,hd₂.div_const A,hd₃.div_const A,?_,?_⟩ <;>
      rw [abs_div, abs_of_pos hA, div_le_one hA]
    · exact (hbounds x).2.1
    · exact (hbounds x).2.2
  have hd (x : ℝ) : HasDerivAt F (f₁ x/A) x := (hderiv x).1.div_const A
  have hLip : LipschitzWith 1 F := by
    apply lipschitzWith_of_nnNorm_deriv_le (fun x => (hd x).differentiableAt)
    intro x
    rw [(hd x).deriv]
    change ‖f₁ x/A‖ ≤ (1 : ℝ)
    rw [Real.norm_eq_abs,abs_div,abs_of_pos hA,div_le_one hA]
    exact (hbounds x).1
  obtain ⟨C,hC,h⟩ := Window.Pairs.conditional_smooth_parts_transfer
  refine ⟨A*C,mul_pos hA hC,?_⟩
  intro q n k hk b hb μ ν τ hτ V
  let S := Fintype.piFinset (fun i => slice (n i) (k i))
  let Z := fun X : (i : Fin q) → Row (n i) => μ+∑ i, score (b i) (X i)
  have hE : expectation S (fun X => F (Z X)) = expectation S (fun X => f (Z X))/A := by
    simp only [F,expectation,← sum_div,div_right_comm]
  have hG : gaussianMean τ (fun x => F (ν+x)) = gaussianMean τ (fun x => f (ν+x))/A := by
    simp only [gaussianMean,F,div_eq_mul_inv,integral_mul_const]
  have hh := h q n k hk b hb F hF hLip μ ν τ hτ
  change |expectation S (fun X => F (Z X)) - gaussianMean τ (fun x => F (ν+x))| ≤ _ at hh
  rw [hE,hG,← sub_div,abs_div,abs_of_pos hA,div_le_iff₀ hA] at hh
  exact hh.trans_eq (by ring)

end WindowTree
