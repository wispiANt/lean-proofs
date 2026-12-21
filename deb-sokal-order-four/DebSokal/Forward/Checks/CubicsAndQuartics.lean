module

public import DebSokal.Forward.Tables.CubicsAndQuartics

/-!
# Signs of the pure cubics and quartic terms

Verify the four successor identities on the simplex for the two pure cubics and all four
degree-four terms. Apply the six initial sign checks to get nonnegativity after any list
of positive factors.
-/

@[expose] public section

namespace DebSokal.Four.Fwd
set_option maxHeartbeats 100000000
set_option maxRecDepth 24000

lemma tick03 : simplex (okStep bank03) = true := by decide +kernel
theorem good03 (l : List ℝ) (hl : ∀ a ∈ l, 0 < a) : Good (eval (frame l) F03) :=
  proves short03 tiny_pay03 tiny_extra03 pass03 tick03 l hl
lemma tick30 : simplex (okStep bank30) = true := by decide +kernel
theorem good30 (l : List ℝ) (hl : ∀ a ∈ l, 0 < a) : Good (eval (frame l) F30) :=
  proves short30 tiny_pay30 tiny_extra30 pass30 tick30 l hl
lemma tick31 : simplex (okStep bank31) = true := by decide +kernel
theorem good31 (l : List ℝ) (hl : ∀ a ∈ l, 0 < a) : Good (eval (frame l) F31) :=
  proves short31 tiny_pay31 tiny_extra31 pass31 tick31 l hl
lemma tick22 : simplex (okStep bank22) = true := by decide +kernel
theorem good22 (l : List ℝ) (hl : ∀ a ∈ l, 0 < a) : Good (eval (frame l) F22) :=
  proves short22 tiny_pay22 tiny_extra22 pass22 tick22 l hl
lemma tick13 : simplex (okStep bank13) = true := by decide +kernel
theorem good13 (l : List ℝ) (hl : ∀ a ∈ l, 0 < a) : Good (eval (frame l) F13) :=
  proves short13 tiny_pay13 tiny_extra13 pass13 tick13 l hl
lemma tick40 : simplex (okStep bank40) = true := by decide +kernel
theorem good40 (l : List ℝ) (hl : ∀ a ∈ l, 0 < a) : Good (eval (frame l) F40) :=
  proves short40 tiny_pay40 tiny_extra40 pass40 tick40 l hl
end DebSokal.Four.Fwd
