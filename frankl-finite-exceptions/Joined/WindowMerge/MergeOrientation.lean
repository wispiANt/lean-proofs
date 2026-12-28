module

public import Mathlib.Tactic.Positivity
public import Joined.WindowMerge.Orientation

@[expose] public section

namespace WindowMerge

noncomputable section

/-- Mass of the mark interval which reverses the time-zero letters at the given time.
For negative times the reversed orientation is used to evaluate the rate. -/
def visibleJump (κ s x y : ℝ) : ℝ :=
  κ * (max s 0 * max (x-y) 0 + max (-s) 0 * max (y-x) 0)

/-- One of the six target configurations. Visible jumps out and in are on disjoint edges. -/
def mergeOrientationMass (κ s z x y w : ℝ) : ℝ :=
  (1 - visibleJump κ s x y - visibleJump κ z y w +
     visibleJump κ s y x + visibleJump κ z w y) / 6

private theorem visibleJump_net (κ s x y : ℝ) :
    visibleJump κ s y x - visibleJump κ s x y = -κ * s * (x-y) := by
  have h (r : ℝ) : max r 0 - max (-r) 0 = r := by
    rcases le_total r 0 with hr | hr
    · simp [max_eq_right hr, max_eq_left (neg_nonneg.mpr hr)]
    · simp [max_eq_left hr, max_eq_right (neg_nonpos.mpr hr)]
  have hg : max (x-y) 0 - max (y-x) 0 = x-y := by
    simpa [neg_sub] using h (x-y)
  unfold visibleJump
  linear_combination -κ * (max s 0-max (-s) 0) * hg - κ * (x-y) * h s

/-- Exact mass for a fixed ordered triple at edge times `s` and `s+t` in §13.1. -/
theorem merge_orientation_mass (κ s t x y w : ℝ) :
    mergeOrientationMass κ s (s+t) x y w =
      (1 - κ*(s*(x-w)+t*(y-w)))/6 := by
  rw [← triple_orientation_kernel]
  unfold mergeOrientationMass
  linarith [visibleJump_net κ s x y, visibleJump_net κ (s+t) y w]

/-- Integrating out the other child and the outside letter gives the first child's pair law. -/
theorem merge_left_marginal (κ s t x y w : ℝ) :
    mergeOrientationMass κ s (s+t) x y w +
      mergeOrientationMass κ s (s+t) x w y =
      (1 - κ*s*(x-(y+w)/2))/3 := by
  simp only [merge_orientation_mass]
  ring

/-- The second child's one-coordinate marginal depends only on its relative time. -/
theorem merge_right_marginal (κ s t x y w : ℝ) :
    mergeOrientationMass κ s (s+t) x y w +
      mergeOrientationMass κ s (s+t) w y x =
      (1 - κ*t*(y-(x+w)/2))/3 := by
  simp only [merge_orientation_mass]
  ring

/-- The aggregate's one-coordinate marginal depends only on the aggregate time. -/
theorem merge_outside_marginal (κ s t x y w : ℝ) :
    mergeOrientationMass κ s (s+t) x y w +
      mergeOrientationMass κ s (s+t) y x w =
      (1 - κ*(s+t)*((x+y)/2-w))/3 := by
  simp only [merge_orientation_mass]
  ring

/-- The two visible marks fit in a single probability experiment whenever the
sum of the absolute-time rate bounds is at most one. -/
theorem merge_visible_jump_capacity (κ s z x y w : ℝ) (hκ : 0 ≤ κ)
    (h : κ * (|s| * |x-y| + |z| * |y-w|) ≤ 1) :
    0 ≤ visibleJump κ s x y ∧ 0 ≤ visibleJump κ z y w ∧
      visibleJump κ s x y + visibleJump κ z y w ≤ 1 := by
  have hbound (u a b : ℝ) : visibleJump κ u a b ≤ κ * (|u| * |a-b|) := by
    unfold visibleJump
    apply mul_le_mul_of_nonneg_left _ hκ
    by_cases hu : 0 ≤ u
    · simp only [max_eq_left hu, max_eq_right (neg_nonpos.mpr hu), zero_mul, add_zero, abs_of_nonneg hu]
      exact mul_le_mul_of_nonneg_left (max_le (le_abs_self _) (abs_nonneg _)) hu
    · have hu' := (lt_of_not_ge hu).le
      simp only [max_eq_right hu', max_eq_left (neg_nonneg.mpr hu'), zero_mul, zero_add, abs_of_nonpos hu']
      exact mul_le_mul_of_nonneg_left (max_le (by simpa [abs_sub_comm] using le_abs_self (b-a))
        (abs_nonneg _)) (neg_nonneg.mpr hu')
  refine ⟨by unfold visibleJump; positivity, by unfold visibleJump; positivity, ?_⟩
  have hb := add_le_add (hbound s x y) (hbound z y w)
  rw [← mul_add] at hb
  exact hb.trans h

end

end WindowMerge
