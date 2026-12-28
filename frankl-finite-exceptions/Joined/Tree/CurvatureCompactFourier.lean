module

public import Joined.Tree.CurvatureCompactDerivatives
public import Joined.Tree.GaussianCurvatureTest

@[expose] public section

open Finset Set MeasureTheory
open scoped FourierTransform

namespace WindowTree

/-- Ordinary and quadratic Fourier norms of a compact smooth test
and its first derivative are uniformly bounded on a fixed interval. -/
theorem curvature_compact_fourier_budget (u : ℝ) (hu : 0 ≤ u) (A : ℕ → ℝ)
    (hA : ∀ j, 0 ≤ A j) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : ℝ → ℝ, ContDiff ℝ 6 f →
      HasCompactSupport f → tsupport f ⊆ Set.Icc (-u) u →
      (∀ j ≤ 6, ∀ x, ‖iteratedDeriv j f x‖ ≤ A j) →
      let g (x : ℝ) : ℂ := f x
      let g' (x : ℝ) : ℂ := (deriv f x : ℝ)
      (∫ x, ‖𝓕 g x‖) ≤ C ∧ (∫ x, ‖𝓕 g' x‖) ≤ C ∧
        (∫ x, (1+x^2)*‖𝓕 g x‖) ≤ C := by
  let B (j : ℕ) := Real.pi*(2*u)*(A j+(4*Real.pi^2)⁻¹*A (j+2))
  have hB (j : ℕ) : 0 ≤ B j := by
    dsimp only [B]
    exact mul_nonneg (by positivity) (add_nonneg (hA j) (mul_nonneg (by positivity) (hA _)))
  let D := (4*Real.pi^2)⁻¹
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  refine ⟨B 0+B 1+D*B 2,add_nonneg (add_nonneg (hB _) (hB _)) (mul_nonneg hD (hB _)),?_⟩
  intro f hf hs hsup hBound g g'
  have hg : ContDiff ℝ 6 g := Complex.ofRealCLM.contDiff.comp hf
  have hcoerce (j : ℕ) (hj : j ≤ 6) : iteratedDeriv j g = fun x => ((iteratedDeriv j f x : ℝ) : ℂ) := by
    induction j with
    | zero => simp only [iteratedDeriv_zero]; rfl
    | succ j ih =>
      rw [iteratedDeriv_succ,ih (by omega)]
      funext x
      have h := hf.differentiable_iteratedDeriv j (by exact_mod_cast (show j < 6 by omega)) x
      have h' := (h.hasDerivAt.ofReal_comp).deriv
      rw [iteratedDeriv_succ]
      exact h'
  have hsg : tsupport g ⊆ tsupport f := tsupport_comp_subset Complex.ofReal_zero f
  have hc (j : ℕ) : tsupport (iteratedDeriv j g) ⊆ tsupport f := by
    induction j with
    | zero => simpa only [iteratedDeriv_zero] using hsg
    | succ j ih =>
      rw [iteratedDeriv_succ]
      exact tsupport_deriv_subset.trans ih
  have hI (j : ℕ) (hd : ContDiff ℝ 2 (iteratedDeriv j g))
      (j₂ : ∀ x, iteratedDeriv 2 (iteratedDeriv j g) x = iteratedDeriv (j+2) g x)
      (hj : j+2 ≤ 6) :
      (∫ x, ‖𝓕 (iteratedDeriv j g) x‖) ≤ B j := by
    refine curvature_uniform_fourier_bound _ u (A j) (A (j+2)) hu (hA _) (hA _) hd
      (hs.of_isClosed_subset (isClosed_tsupport _) (hc j)) ((hc j).trans hsup) ?_ ?_
    · intro x
      rw [hcoerce j (by omega),Complex.norm_real]
      exact hBound j (by omega) x
    · intro x
      rw [j₂,hcoerce (j+2) hj,Complex.norm_real]
      exact hBound (j+2) hj x
  have hsum (j : ℕ) (x : ℝ) : iteratedDeriv 2 (iteratedDeriv j g) x = iteratedDeriv (j+2) g x := by
    simp only [iteratedDeriv_succ,iteratedDeriv_zero,Nat.reduceAdd]
  have h₀ : (∫ x, ‖𝓕 g x‖) ≤ B 0 := by
    have hd : ContDiff ℝ 2 g := hg.of_le (by norm_num)
    simpa only [iteratedDeriv_zero] using hI 0 (by simpa only [iteratedDeriv_zero] using hd) (hsum 0) (by decide)
  have h₁d : ContDiff ℝ 5 (deriv g) := hg.deriv'
  have h₁ : (∫ x, ‖𝓕 g' x‖) ≤ B 1 := by
    have he : iteratedDeriv 1 g = g' := by rw [hcoerce 1 (by decide),iteratedDeriv_one]
    rw [← he]
    have hd : ContDiff ℝ 2 (iteratedDeriv 1 g) := by rw [iteratedDeriv_one]; exact h₁d.of_le (by norm_num)
    exact hI 1 hd (hsum 1) (by decide)
  have h₂d : ContDiff ℝ 4 (deriv (deriv g)) := h₁d.deriv'
  have hd₂ : ContDiff ℝ 2 (deriv (deriv g)) := h₂d.of_le (by norm_num)
  have h₂ := hI 2 (by simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using hd₂) (hsum 2) (by decide)
  have hQ := (curvature_quadratic_fourier g (hg.of_le (by norm_num))
    (hs.of_isClosed_subset (isClosed_tsupport _) hsg)).2
  refine ⟨h₀.trans ?_,h₁.trans ?_,?_⟩
  · linarith only [hB 1,mul_nonneg hD (hB 2)]
  · linarith only [hB 0,mul_nonneg hD (hB 2)]
  · rw [hQ]
    exact (add_le_add h₀ (mul_le_mul_of_nonneg_left h₂ hD)).trans (by linarith only [hB 1])

end WindowTree
