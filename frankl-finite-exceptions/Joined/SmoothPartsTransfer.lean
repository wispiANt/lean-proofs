module

public import Joined.SmoothShiftTransfer

@[expose] public section

open Finset Window MeasureTheory ProbabilityTheory LastTools
open scoped NNReal BigOperators

namespace Window.Pairs
noncomputable section

/-- Smooth conditional Gaussian comparison for independent free parts
with arbitrary valid sample sizes and a common affine shift. -/
theorem conditional_smooth_parts_transfer :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) (n k : Fin q → ℕ),
      (∀ i, k i ≤ n i) → ∀ (b : (i : Fin q) → Fin (n i) → ℝ),
      (∀ i, Centered (b i)) → ∀ (f : ℝ → ℝ), SmoothTest f → LipschitzWith 1 f →
      ∀ μ ν τ : ℝ, 0 ≤ τ →
        let V (i : Fin q) := sliceVariance (k i) (score (b i))
        |expectation (Fintype.piFinset (fun i => slice (n i) (k i)))
          (fun X => f (μ + ∑ i, score (b i) (X i))) -
            gaussianMean τ (fun x => f (ν+x))| ≤
          C * (∑ i, (((min (k i) (n i-k i) : ℕ) : ℝ) / n i *
            (∑ j, |b i j|^3) + V i/n i)) + |μ-ν| + |(∑ i, V i)-τ^2|/2 := by
  obtain ⟨C,hC,hSlice⟩ := conditional_smooth_test_transfer
  obtain ⟨_,_,_,_,hVar⟩ := WindowCompare.smooth_normal
  refine ⟨C,hC,?_⟩
  intro q n k hk b hb f hf hLip μ ν τ hτ V
  let σ := Real.sqrt (∑ i, V i)
  let v (i : Fin q) : ℝ≥0 := ⟨V i, by dsimp [V,sliceVariance,expectation]; positivity⟩
  let e (i : Fin q) := C * (((min (k i) (n i-k i) : ℕ) : ℝ) / n i *
    (∑ j, |b i j|^3) + V i/n i)
  let S (i : Fin q) := slice (n i) (k i)
  have hS (i : Fin q) : (S i).Nonempty := powersetCard_nonempty.mpr (by simpa using hk i)
  have hgrowth : ∃ D : ℝ, 0 ≤ D ∧ ∀ x, |f x| ≤ D*(1+|x|)^2 := by
    refine ⟨|f 0|+1, by positivity, fun x => ?_⟩
    have hl := hLip.dist_le_mul x 0
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul, sub_zero] at hl
    have he := abs_add_le (f x-f 0) (f 0)
    rw [sub_add_cancel] at he
    have ha : 0 ≤ |x| := abs_nonneg x
    have hf₀ : 0 ≤ |f 0| := abs_nonneg _
    calc
      |f x| ≤ |x|+|f 0| := by linarith
      _ ≤ (|f 0|+1)*(1+|x|) := by nlinarith only [mul_nonneg ha hf₀]
      _ ≤ (|f 0|+1)*(1+|x|)^2 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        nlinarith only [ha, sq_nonneg |x|]
  have hc (i : Fin q) (t : ℝ) :
      |(𝔼 X ∈ S i, f (t + score (b i) X)) -
        (∫ z, f (t+z) ∂gaussianReal 0 (v i))| ≤ e i := by
    have hV : 0 ≤ V i := (v i).coe_nonneg
    have h := hSlice (n i) (k i) (hk i) (b i) (hb i) f hf hLip t t (Real.sqrt (V i))
      (Real.sqrt_nonneg _)
    rw [WindowCompare.gaussian_integral_scaled (v i) (show Continuous (fun x => f (t+x)) from
      hLip.continuous.comp (by fun_prop)), expect_eq_sum_div_card]
    change |expectation (S i) (fun X => f (t+score (b i) X)) -
      gaussianMean (Real.sqrt (V i)) (fun x => f (t+x))| ≤ e i
    simpa only [S,e,V,sub_self,abs_zero,add_zero,Real.sq_sqrt (show 0 ≤ sliceVariance (k i) (score (b i)) from hV),
      zero_div] using h
  have hfirst := WindowCompare.finite_smooth_sum q S (fun i => score (b i)) v e f hS
    hLip.continuous hgrowth hc μ
  rw [expect_eq_sum_div_card, WindowCompare.gaussian_integral_scaled _ (show Continuous (fun x => f (μ+x)) from
    hLip.continuous.comp (by fun_prop))] at hfirst
  have hv : ((∑ i, v i : ℝ≥0) : ℝ) = ∑ i, V i := by push_cast; rfl
  rw [hv] at hfirst
  let E := expectation (Fintype.piFinset S) (fun X => f (μ + ∑ i, score (b i) (X i)))
  let Gμ := gaussianMean σ (fun x => f (μ+x))
  let Gν := gaussianMean σ (fun x => f (ν+x))
  let Gτ := gaussianMean τ (fun x => f (ν+x))
  change |E-Gμ| ≤ ∑ i, e i at hfirst
  have hshift : |Gμ-Gν| ≤ |μ-ν| := gaussian_shift_le f hLip σ μ ν
  have hV : 0 ≤ ∑ i, V i := sum_nonneg fun i _ => (v i).coe_nonneg
  have hvar := hVar σ τ (Real.sqrt_nonneg _) hτ (fun x => f (ν+x))
    (translated_smooth_test f hf ν)
  rw [show σ^2 = ∑ i, V i from Real.sq_sqrt hV] at hvar
  change |Gν-Gτ| ≤ _ at hvar
  change |E-Gτ| ≤ _
  exact ((abs_sub_le E Gμ Gτ).trans (add_le_add le_rfl (abs_sub_le Gμ Gν Gτ))).trans
    (by rw [← mul_sum] at hfirst; linarith only [hfirst,hshift,hvar])

end
end Window.Pairs
