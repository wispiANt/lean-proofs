module

public import Myers.RectJoin0
public import Myers.RectJoin1

@[expose] public section

namespace Myers.Rect
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

theorem finite {o : Bool} {s h : ℕ} {U : ℚ → ℚ} {A Z : ℚ → ℚ → ℚ} {l : ℚ → ℚ}
    {σ : ℚ → ℚ → ℚ} {T : ℚ → ℚ} (H : Formula o s h U A Z l σ T)
    (hr : FiniteRange o s h) : Covered o s h U A T := by
  have hs : Rows o 2 384 := by cases o; exact joined0; exact joined1
  exact hs.done hr H

end Myers.Rect
