module

public import FixedProof.Exchange.Integrality
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Tactic.Linarith

@[expose] public section

open Finset
open scoped BigOperators Classical

namespace Exchange

/-- The central absolute slack and the second moment of the normalized
score control the bounded slack required by Lemma 45. -/
theorem clipped_slack_of_central {Ω : Type*} [Fintype Ω] (y e : Ω → ℝ)
    {α β : ℝ} (central : avg (fun w => if |y w| ≤ 1 then |e w| else 0) ≤ α)
    (tail : avg (fun w => (y w) ^ 2) ≤ β) :
    avg (fun w => min |e w| 1) ≤ α + β := by
  refine le_trans ?_ (add_le_add central tail)
  unfold avg
  rw [← expect_add_distrib]
  apply expect_le_expect
  intro w _
  by_cases hw : |y w| ≤ 1
  · rw [ite_eq_left hw]
    exact (min_le_left _ _).trans (le_add_of_nonneg_right (sq_nonneg _))
  · rw [ite_eq_right hw, zero_add]
    apply (min_le_right _ _).trans
    have h : 1 ≤ |y w| := le_of_lt (not_le.mp hw)
    rw [← sq_abs]
    nlinarith only [h, sq_nonneg (|y w| - 1)]

/-- The vanishing-scale branch applies the log-free integrality theorem
after bounding central absolute slack and the normalized score's second moment. -/
theorem integral_of_central_slack {r : ℕ} (hr : 3 ≤ r)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ {m N L : ℕ} {K E : ℤ} {h D : ℝ} {f : Test m N}
      {c : Fin m → ℝ} {d : Fin N → ℝ} {y : Orders m N → ℝ} {α β : ℝ},
      let B := (r - 1) * L
      let T := cutoff B L K E f
      let e := fun w => (T w : ℝ) -
        partner r B L K E f (inside K (T w) w) (outside E (T w) w)
      Geometry r m N L K E h → Nested B L f → 1 ≤ D →
      (∑ x, c x) = 0 → (∑ x, d x) = 0 →
      (∑ x, (c x) ^ 2) + (∑ x, (d x) ^ 2) ≤ D ^ 2 →
      avg (fun w => |(T w : ℝ)| ^ 12) ≤ D ^ 12 →
      h ≤ δ → D ≤ δ * √(m : ℝ) → (L : ℝ) ≤ δ * m →
      avg (fun w => ((T w : ℝ) - score c d (inside K 0 w) (outside E 0 w)) ^ 2)
        ≤ δ * D ^ 2 →
      avg (fun w => if |y w| ≤ 1 then |e w| else 0) ≤ α →
      avg (fun w => (y w) ^ 2) ≤ β → α + β ≤ δ →
      (∑ x, distSq (c x)) + (∑ x, distSq (d x)) ≤ ε * D ^ 2 := by
  obtain ⟨δ, hδ, round⟩ := lemma45 hr hε
  refine ⟨δ, hδ, ?_⟩
  intro m N L K E h D f c d y α β B T e geom nested D1 ci co norm moment
    hh hD hL approx central tail budget
  exact round (c := c) (d := d) geom nested D1 ci co norm moment hh hD hL approx
    ((clipped_slack_of_central y e central tail).trans budget)

end Exchange
