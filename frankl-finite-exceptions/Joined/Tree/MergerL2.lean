module

public import Joined.Tree.CurvatureOverlapBound

@[expose] public section

open Finset Last.Lev WindowSlices Window
open scoped BigOperators

namespace WindowTree

/-- The merger overlap estimate before bounding either centered test
by one. The two marginal variance factors are retained. -/
theorem merger_overlap_centered_bound {m a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hsize : (a : ℝ)+b ≤ (4/5 : ℝ)*m)
    (hcomp₁ : (a : ℝ) ≤ 6*b) (hcomp₂ : (b : ℝ) ≤ 6*a) (f g : Row m → ℝ) :
    |𝔼 X ∈ slice m a, f X*(one univ b g X-dis univ b g X)| ≤
      (200/((a : ℝ)+b))*Real.sqrt (ms univ a f)*Real.sqrt (ms univ b g) := by
  let L := 200/((a : ℝ)+b)
  let T := fun X => one (univ : Row m) b g X-dis (univ : Row m) b g X
  have hL : 0 ≤ L := by positivity
  have hf : 0 ≤ ms univ a f := by rw [ms_apply]; exact expect_nonneg fun _ _ => sq_nonneg _
  have hg : 0 ≤ ms univ b g := by rw [ms_apply]; exact expect_nonneg fun _ _ => sq_nonneg _
  have ht : ms univ a T ≤ L^2*ms univ b g :=
    overlap_operator_two (I := (univ : Row m)) ha hb (by simpa using hsize) hcomp₁ hcomp₂ g
  have hc := expect_mul_sq_le_sq_mul_sq (slice m a) f T
  change (𝔼 X ∈ slice m a, f X*T X)^2 ≤ ms univ a f * ms univ a T at hc
  change |𝔼 X ∈ slice m a, f X*T X| ≤ L*Real.sqrt (ms univ a f)*Real.sqrt (ms univ b g)
  apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by positivity)
  rw [sq_abs, mul_pow, mul_pow,Real.sq_sqrt hf,Real.sq_sqrt hg]
  exact hc.trans ((mul_le_mul_of_nonneg_left ht hf).trans_eq (by ring))

/-- Averaging over the second part preserves the product of the two
centered L² scales. The second-part pair can have any joint law. -/
theorem merger_overlap_averaged_bound {Ω : Type*} {m a b : ℕ} (S : Finset Ω)
    (ha : 0 < a) (hb : 0 < b) (hsize : (a : ℝ)+b ≤ (4/5 : ℝ)*m)
    (hcomp₁ : (a : ℝ) ≤ 6*b) (hcomp₂ : (b : ℝ) ≤ 6*a) (f g : Ω → Row m → ℝ) :
    |𝔼 y ∈ S, 𝔼 X ∈ slice m a, f y X*(one univ b (g y) X-dis univ b (g y) X)| ≤
      (200/((a : ℝ)+b))*
        Real.sqrt (𝔼 y ∈ S, ms univ a (f y))*Real.sqrt (𝔼 y ∈ S, ms univ b (g y)) := by
  let L := 200/((a : ℝ)+b)
  let F (y : Ω) := Real.sqrt (ms univ a (f y))
  let G (y : Ω) := Real.sqrt (ms univ b (g y))
  have hL : 0 ≤ L := by positivity
  have hf (y : Ω) : F y^2 = ms univ a (f y) :=
    Real.sq_sqrt (by rw [ms_apply]; exact expect_nonneg fun _ _ => sq_nonneg _)
  have hg (y : Ω) : G y^2 = ms univ b (g y) :=
    Real.sq_sqrt (by rw [ms_apply]; exact expect_nonneg fun _ _ => sq_nonneg _)
  have h := expect_mul_sq_le_sq_mul_sq S F G
  simp only [hf,hg] at h
  have h' : (𝔼 y ∈ S, F y*G y) ≤
      Real.sqrt (𝔼 y ∈ S, ms univ a (f y))*Real.sqrt (𝔼 y ∈ S, ms univ b (g y)) := by
    apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by positivity)
    rw [mul_pow, Real.sq_sqrt, Real.sq_sqrt]
    · exact h
    all_goals
      apply expect_nonneg
      intro y _
      rw [ms_apply]
      exact expect_nonneg fun _ _ => sq_nonneg _
  refine (abs_expect_le _ _).trans ((expect_le_expect (g := fun y => L*F y*G y) fun y _ => ?_).trans ?_)
  · exact merger_overlap_centered_bound ha hb hsize hcomp₁ hcomp₂ (f y) (g y)
  · rw [show (𝔼 y ∈ S, L*F y*G y) = L*(𝔼 y ∈ S, F y*G y) by simp_rw [mul_assoc,← mul_expect]]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h' hL

end WindowTree
