module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Complex.RealDeriv
public import Joined.Tree.CurvaturePairCutoffRemoval
public import Joined.Tree.CurvatureWeightedFourier

@[expose] public section

open Finset Set MeasureTheory
open scoped FourierTransform

namespace WindowTree

/-- A single bump function gives compact approximations with uniform
bounds on all six derivatives of the tests. -/
theorem curvature_compact_derivatives (u : ℝ) (hu : 0 < u) (A : ℕ → ℝ)
    (hA : ∀ j, 0 ≤ A j) :
    ∃ B : ℕ → ℝ, (∀ j, 0 ≤ B j) ∧
      ∀ (f : ℝ → ℝ), ContDiff ℝ 6 f →
      (∀ j ≤ 6, ∀ x ∈ Set.Icc (-(2*u)) (2*u), ‖iteratedDeriv j f x‖ ≤ A j) →
      ∃ χ : ContDiffBump (0 : ℝ),
        (∀ x, χ x ∈ Set.Icc 0 1) ∧ (∀ x, |x| ≤ u → χ x = 1) ∧
        let g : ℝ → ℝ := fun x => χ x*f x
        ContDiff ℝ 6 g ∧ HasCompactSupport g ∧
          tsupport g ⊆ Set.Icc (-(2*u)) (2*u) ∧
          (∀ j ≤ 6, ∀ x, ‖iteratedDeriv j g x‖ ≤ B j) := by
  let χ : ContDiffBump (0 : ℝ) := ⟨u,2*u,hu,by linarith⟩
  let J := Set.Icc (-(2*u)) (2*u)
  have hc (j : ℕ) : Continuous (iteratedDeriv j χ) :=
    χ.contDiff.continuous_iteratedDeriv j le_rfl
  have hh (j : ℕ) : ∃ C : ℝ, ∀ x ∈ J, ‖iteratedDeriv j χ x‖ ≤ C := by
    obtain ⟨C,hC⟩ := isCompact_Icc.bddAbove_image (hc j).norm.continuousOn
    exact ⟨C,fun x hx => hC (mem_image_of_mem _ hx)⟩
  choose C hC using hh
  let B (j : ℕ) := ∑ k ∈ range (j+1), (j.choose k : ℝ)*max 0 (C k)*A (j-k)
  have hB (j : ℕ) : 0 ≤ B j := sum_nonneg fun k _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (le_max_left _ _)) (hA _)
  refine ⟨B,hB,fun f hf hF => ⟨χ,fun x => ⟨χ.nonneg,χ.le_one⟩,?_,?_⟩⟩
  · intro x hx
    apply χ.one_of_mem_closedBall
    simpa only [Metric.mem_closedBall,Real.dist_eq,sub_zero,χ] using hx
  · let g : ℝ → ℝ := fun x => χ x*f x
    have hg : ContDiff ℝ 6 g := χ.contDiff.mul hf
    have hs : HasCompactSupport g := χ.hasCompactSupport.mul_right
    have hj : tsupport g ⊆ J := by
      have h : tsupport g ⊆ tsupport χ :=
        closure_mono (fun x hx => by
          rw [Function.mem_support] at hx ⊢
          exact fun he => hx (by dsimp [g]; rw [he,zero_mul]))
      refine h.trans ?_
      rw [χ.tsupport_eq]
      intro x hx
      rw [Metric.mem_closedBall,Real.dist_eq,sub_zero] at hx
      exact abs_le.mp hx
    refine ⟨hg,hs,hj,fun j hJ x => ?_⟩
    change ‖iteratedDeriv j g x‖ ≤ B j
    by_cases hx : x ∈ J
    · have hd (k : ℕ) (hk : k ∈ range (j+1)) :
        ‖(j.choose k : ℝ)*iteratedDeriv k χ x*iteratedDeriv (j-k) f x‖ ≤
          (j.choose k : ℝ)*max 0 (C k)*A (j-k) := by
        simp only [norm_mul,Real.norm_of_nonneg (Nat.cast_nonneg _)]
        exact mul_le_mul (mul_le_mul_of_nonneg_left
          ((hC k x hx).trans (le_max_right _ _)) (Nat.cast_nonneg _))
          (hF (j-k) ((Nat.sub_le _ _).trans hJ) x hx) (norm_nonneg _) (by positivity)
      rw [show g = (χ : ℝ → ℝ)*f from rfl,
        iteratedDeriv_mul χ.contDiff.contDiffAt (hf.of_le (by exact_mod_cast hJ)).contDiffAt]
      exact (norm_sum_le _ _).trans (sum_le_sum hd)
    · have hsupport (k : ℕ) : tsupport (iteratedDeriv k g) ⊆ tsupport g := by
        induction k with
        | zero => rw [iteratedDeriv_zero]
        | succ k ih =>
          rw [iteratedDeriv_succ]
          exact (show tsupport (deriv (iteratedDeriv k g)) ⊆ tsupport (iteratedDeriv k g) from
            tsupport_deriv_subset).trans ih
      rw [image_eq_zero_of_notMem_tsupport (show x ∉ tsupport (iteratedDeriv j g) from
        fun hm => hx (hj (hsupport j hm))),norm_zero]
      exact hB j

end WindowTree
