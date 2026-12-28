module

public import Joined.Tree.CurvatureCompactFourier

@[expose] public section

open Set MeasureTheory
open scoped FourierTransform

namespace WindowTree

/-- Uniform finite compact-test constants on the fixed unit
localization, including the second-order Taylor estimate. -/
theorem curvature_compact_test_budget (A : ℕ → ℝ) (hA : ∀ j, 0 ≤ A j) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : ℝ → ℝ, ContDiff ℝ 6 f →
      (∀ j ≤ 6, ∀ x ∈ Set.Icc (-2) 2, ‖iteratedDeriv j f x‖ ≤ A j) →
      ∃ χ : ContDiffBump (0 : ℝ), (∀ x, χ x ∈ Set.Icc 0 1) ∧ (∀ x, |x| ≤ 1 → χ x = 1) ∧
      let g (x : ℝ) := χ x*f x
      let g' := deriv g
      let g'' := deriv g'
      (∀ x, HasDerivAt g (g' x) x) ∧ (∀ x, HasDerivAt g' (g'' x) x) ∧
      (∀ x, |g' x| ≤ C) ∧ (∀ x, |g'' x| ≤ C) ∧
      (∀ x y, |g x-g y| ≤ C*|x-y|) ∧ (∀ x y, |g (x+y)-g x-g' x*y| ≤ C*y^2) ∧
      ContDiff ℝ 4 (fun x => (g x : ℂ)) ∧ HasCompactSupport (fun x => (g x : ℂ)) ∧
      ContDiff ℝ 2 (fun x => (g' x : ℂ)) ∧ HasCompactSupport (fun x => (g' x : ℂ)) ∧
      (∫ x, ‖𝓕 (fun z => (g z : ℂ)) x‖) ≤ C ∧
      (∫ x, ‖𝓕 (fun z => (g' z : ℂ)) x‖) ≤ C ∧
      (∫ x, (1+x^2)*‖𝓕 (fun z => (g z : ℂ)) x‖) ≤ C := by
  obtain ⟨B,hB,HB⟩ := curvature_compact_derivatives 1 one_pos A hA
  obtain ⟨D,hD,HD⟩ := curvature_compact_fourier_budget 2 (by norm_num) B hB
  let C := B 1+B 2+D+1
  have hC : 0 < C := by dsimp only [C]; linarith only [hB 1,hB 2,hD]
  refine ⟨C,hC,?_⟩
  intro f hf hAf
  obtain ⟨χ,hχ,hχ₀,hg,hs,hS,hDer⟩ := HB f hf (by simpa only [mul_one] using hAf)
  let g (x : ℝ) := χ x*f x
  let g' := deriv g
  let g'' := deriv g'
  have hg' : ContDiff ℝ 5 g' := hg.deriv'
  have hd (x : ℝ) : HasDerivAt g (g' x) x := (hg.differentiable (by norm_num) x).hasDerivAt
  have hd' (x : ℝ) : HasDerivAt g' (g'' x) x := (hg'.differentiable (by norm_num) x).hasDerivAt
  have h₁ (x : ℝ) : |g' x| ≤ B 1 := by
    rw [← Real.norm_eq_abs]
    simpa only [iteratedDeriv_one] using hDer 1 (by decide) x
  have h₂ (x : ℝ) : |g'' x| ≤ B 2 := by
    rw [← Real.norm_eq_abs]
    simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using hDer 2 (by decide) x
  have hC₁ : B 1 ≤ C := by dsimp only [C]; linarith only [hB 2,hD]
  have hC₂ : B 2 ≤ C := by dsimp only [C]; linarith only [hB 1,hD]
  have hD' : D ≤ C := by dsimp only [C]; linarith only [hB 1,hB 2]
  have hLip (x y : ℝ) : |g x-g y| ≤ C*|x-y| := by
    have h := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
      (f := g) (C := C) (fun t _ => (hd t).differentiableAt)
      (fun t _ => by rw [(hd t).deriv,Real.norm_eq_abs]; exact (h₁ t).trans hC₁)
      (mem_univ y) (mem_univ x)
    simpa only [Real.norm_eq_abs] using h
  have hLip' (x y : ℝ) : |g' x-g' y| ≤ C*|x-y| := by
    have h := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
      (f := g') (C := C) (fun t _ => (hd' t).differentiableAt)
      (fun t _ => by rw [(hd' t).deriv,Real.norm_eq_abs]; exact (h₂ t).trans hC₂)
      (mem_univ y) (mem_univ x)
    simpa only [Real.norm_eq_abs] using h
  have hTaylor (x y : ℝ) : |g (x+y)-g x-g' x*y| ≤ C*y^2 := by
    let W (t : ℝ) := g t-t*g' x
    have hW (t : ℝ) : HasDerivAt W (g' t-g' x) t := by
      simpa only [W,Pi.sub_def,id_eq,one_mul] using (hd t).sub ((hasDerivAt_id t).mul_const (g' x))
    have ht := (convex_Icc (min x (x+y)) (max x (x+y))).norm_image_sub_le_of_norm_deriv_le
      (f := W) (C := C*|y|) (fun t _ => (hW t).differentiableAt)
      (fun t ht => by
        rw [(hW t).deriv,Real.norm_eq_abs]
        have h := Set.abs_sub_left_of_mem_uIcc ht
        rw [add_sub_cancel_left] at h
        exact (hLip' t x).trans (mul_le_mul_of_nonneg_left h hC.le))
      (Set.left_mem_uIcc) (Set.right_mem_uIcc)
    simp only [Real.norm_eq_abs, add_sub_cancel_left,mul_assoc,← sq,sq_abs] at ht
    have hEq : W (x+y)-W x = g (x+y)-g x-g' x*y := by dsimp [W]; ring
    rwa [hEq] at ht
  have hComp {u : ℝ → ℝ} (hu : HasCompactSupport u) : HasCompactSupport (fun x => (u x : ℂ)) :=
    hu.of_isClosed_subset (isClosed_tsupport _) (tsupport_comp_subset Complex.ofReal_zero u)
  obtain ⟨hF,hF',hF₂⟩ := HD g hg hs (by simpa only [mul_one] using hS) hDer
  refine ⟨χ,hχ,hχ₀,hd,hd',fun x => (h₁ x).trans hC₁,fun x => (h₂ x).trans hC₂,
    hLip,hTaylor,Complex.ofRealCLM.contDiff.comp (hg.of_le (by norm_num)),hComp hs,
    Complex.ofRealCLM.contDiff.comp (hg'.of_le (by norm_num)),hComp hs.deriv,
    hF.trans hD',hF'.trans hD',hF₂.trans hD'⟩

end WindowTree
