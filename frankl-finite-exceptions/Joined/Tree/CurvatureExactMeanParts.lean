module

public import Joined.Tree.CurvatureNormal

@[expose] public section

open Finset Window MeasureTheory ProbabilityTheory LastTools Window.Pairs
open scoped NNReal BigOperators

namespace WindowTree
noncomputable section

/-- Smooth conditional Gaussian comparison for independent free parts
with the exact common mean and a prescribed nonnegative Gaussian scale. -/
theorem curvature_exact_mean_smooth_parts :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) (n k : Fin q → ℕ),
      (∀ i, k i ≤ n i) → ∀ (b : (i : Fin q) → Fin (n i) → ℝ),
      (∀ i, Centered (b i)) → ∀ (f : ℝ → ℝ), SmoothTest f → Continuous f →
      (∃ D : ℝ, 0 ≤ D ∧ ∀ x, |f x| ≤ D*(1+|x|)^2) →
      ∀ μ τ : ℝ, 0 ≤ τ →
        let V (i : Fin q) := sliceVariance (k i) (score (b i))
        |expectation (Fintype.piFinset (fun i => slice (n i) (k i)))
          (fun X => f (μ + ∑ i, score (b i) (X i))) -
            gaussianMean τ (fun x => f (μ+x))| ≤
          C * (∑ i, (((min (k i) (n i-k i) : ℕ) : ℝ) / n i *
            (∑ j, |b i j|^3) + V i/n i)) + |(∑ i, V i)-τ^2|/2 := by
  obtain ⟨C,hC,hSlice⟩ := smooth_normal_all_slice_sizes
  obtain ⟨_,_,_,_,hVar⟩ := WindowCompare.smooth_normal
  refine ⟨C,hC,?_⟩
  intro q n k hk b hb f hf hfc hgrowth μ τ hτ V
  let σ := Real.sqrt (∑ i, V i)
  let v (i : Fin q) : ℝ≥0 := ⟨V i, by dsimp [V,sliceVariance,expectation]; positivity⟩
  let e (i : Fin q) := C * (((min (k i) (n i-k i) : ℕ) : ℝ) / n i *
    (∑ j, |b i j|^3) + V i/n i)
  let S (i : Fin q) := slice (n i) (k i)
  have hS (i : Fin q) : (S i).Nonempty := powersetCard_nonempty.mpr (by simpa using hk i)
  have hc (i : Fin q) (t : ℝ) :
      |(𝔼 X ∈ S i, f (t + score (b i) X)) -
        (∫ z, f (t+z) ∂gaussianReal 0 (v i))| ≤ e i := by
    have hV : 0 ≤ V i := (v i).coe_nonneg
    have h := hSlice (n i) (k i) (hk i) (b i) (hb i) (fun x => f (t+x)) (translated_smooth_test f hf t)
    rw [WindowCompare.gaussian_integral_scaled (v i) (show Continuous (fun x => f (t+x)) from
      hfc.comp (by fun_prop)), expect_eq_sum_div_card]
    change |expectation (S i) (fun X => f (t+score (b i) X)) -
      gaussianMean (Real.sqrt (V i)) (fun x => f (t+x))| ≤ e i
    simpa only [S,e,V,sub_self,abs_zero,add_zero,Real.sq_sqrt (show 0 ≤ sliceVariance (k i) (score (b i)) from hV),
      zero_div] using h
  have hfirst := WindowCompare.finite_smooth_sum q S (fun i => score (b i)) v e f hS
    hfc hgrowth hc μ
  rw [expect_eq_sum_div_card, WindowCompare.gaussian_integral_scaled _ (show Continuous (fun x => f (μ+x)) from
    hfc.comp (by fun_prop))] at hfirst
  have hv : ((∑ i, v i : ℝ≥0) : ℝ) = ∑ i, V i := by push_cast; rfl
  rw [hv] at hfirst
  let E := expectation (Fintype.piFinset S) (fun X => f (μ + ∑ i, score (b i) (X i)))
  let Gμ := gaussianMean σ (fun x => f (μ+x))
  let Gτ := gaussianMean τ (fun x => f (μ+x))
  change |E-Gμ| ≤ ∑ i, e i at hfirst
  have hV : 0 ≤ ∑ i, V i := sum_nonneg fun i _ => (v i).coe_nonneg
  have hvar := hVar σ τ (Real.sqrt_nonneg _) hτ (fun x => f (μ+x))
    (translated_smooth_test f hf μ)
  rw [show σ^2 = ∑ i, V i from Real.sq_sqrt hV] at hvar
  change |Gμ-Gτ| ≤ _ at hvar
  change |E-Gτ| ≤ _
  exact (abs_sub_le E Gμ Gτ).trans
    (by rw [← mul_sum] at hfirst; linarith only [hfirst,hvar])

end
end WindowTree
