module

public import Joined.Tree.CurvatureDrift
public import Joined.Tree.CurvatureNarrowWeight

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowTree

/-- Undo the small-width localization in the first weighted
cutoff pairing. The constant part of the original test is
kept as the separate mean term. -/
theorem curvature_first_remove_localization {Ω : Type*} (S : Finset Ω)
    (μ T Z R : Ω → ℝ) (m M P A : ℝ) (g w : ℝ → ℝ)
    (hM : 0 ≤ M) (hP : 0 < P) (hA : 0 ≤ A)
    (hμ : ∀ x ∈ S, 0 ≤ μ x) (hClip : ∀ x ∈ S, |T x-m| ≤ 2*M)
    (hNear : ∀ t, |t| ≤ 4*(M/P) → w t = g t-g 0)
    (hg : ∀ t, |g t-g 0| ≤ A*|t|) (hw : ∀ t, |w t| ≤ A*(M/P)) :
    |(∑ x ∈ S, μ x*R x*(g (Z x/P)-g 0))-(∑ x ∈ S, μ x*R x*w (Z x/P))| ≤
      (4*A/P)*(Real.sqrt (∑ x ∈ S, μ x*(R x)^2)*
        Real.sqrt (∑ x ∈ S, μ x*(T x-m-Z x)^2)) := by
  let D (x : Ω) := g (Z x/P)-g 0-w (Z x/P)
  let V := S.filter (fun x => 4*M < |Z x|)
  have hEq : (∑ x ∈ S, μ x*R x*(g (Z x/P)-g 0))-(∑ x ∈ S, μ x*R x*w (Z x/P)) =
      ∑ x ∈ V, μ x*R x*D x := by
    rw [← sum_sub_distrib]
    simp only [V,sum_filter]
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : 4*M < |Z x|
    · simp only [hx,if_true,D,mul_sub]
    · have h' : |Z x/P| ≤ 4*(M/P) := by
        rw [abs_div,abs_of_pos hP,← mul_div_assoc]
        exact div_le_div_of_nonneg_right (le_of_not_gt hx) hP.le
      simp only [hx,if_false,hNear _ h',sub_self]
  rw [hEq]
  have hBound (x : Ω) (hx : x ∈ V) : |D x| ≤ (2*A/P)*|Z x| := by
    have hFar := (mem_filter.mp hx).2
    have hMZ : M ≤ |Z x| := by linarith
    calc
      _ ≤ |g (Z x/P)-g 0|+|w (Z x/P)| := abs_sub _ _
      _ ≤ A*|Z x/P|+A*(M/P) := add_le_add (hg _) (hw _)
      _ ≤ A*|Z x/P|+A*(|Z x|/P) := add_le_add (le_refl _)
        (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hMZ hP.le) hA)
      _ = _ := by rw [abs_div,abs_of_pos hP]; ring
  refine (abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ x ∈ V, (2*A/P)*(μ x*(|R x| *|Z x|)) := by
      refine sum_le_sum fun x hx => ?_
      have hμx := hμ x (mem_filter.mp hx).1
      rw [abs_mul,abs_mul,abs_of_nonneg hμx]
      exact (mul_le_mul_of_nonneg_left (hBound x hx) (by positivity)).trans_eq (by ring)
    _ ≤ _ := by
      rw [← mul_sum]
      refine (mul_le_mul_of_nonneg_left (curvature_far_score S μ T Z R m M hμ hClip) (by positivity)).trans_eq ?_
      ring

end WindowTree
