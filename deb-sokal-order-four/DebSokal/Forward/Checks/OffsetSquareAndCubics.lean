module

public import DebSokal.Forward.Tables.OffsetSquareAndCubics

/-!
# Signs of the squared offset and mixed cubics

Check the transitions on the simplex for F20, F12 and F21. The initial sign checks and
propagation give the required weak signs of these three coefficients on ordered columns.
-/

@[expose] public section

namespace DebSokal.Four.Fwd
set_option maxHeartbeats 100000000
set_option maxRecDepth 24000

lemma tick20 : simplex (okStep bank20) = true := by decide +kernel
theorem good20 (l : List ℝ) (hl : ∀ a ∈ l, 0 < a) : Good (eval (frame l) F20) :=
  proves short20 tiny_pay20 tiny_extra20 pass20 tick20 l hl
lemma tick12 : simplex (okStep bank12) = true := by decide +kernel
theorem good12 (l : List ℝ) (hl : ∀ a ∈ l, 0 < a) : Good (eval (frame l) F12) :=
  proves short12 tiny_pay12 tiny_extra12 pass12 tick12 l hl
lemma tick21 : simplex (okStep bank21) = true := by decide +kernel
theorem good21 (l : List ℝ) (hl : ∀ a ∈ l, 0 < a) : Good (eval (frame l) F21) :=
  proves short21 tiny_pay21 tiny_extra21 pass21 tick21 l hl
end DebSokal.Four.Fwd
