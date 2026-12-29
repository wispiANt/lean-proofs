module

public import Myers.Four
public import Myers.Five

@[expose] public section

/-! Assembly with each remaining obligation explicit. The two ranges
excluded by the scalar estimates are included in the conclusion. -/
namespace Myers
open Payment

def EvenKernels : Prop :=
  ∀ s h, 2 ≤ s → ¬(s = 2 ∧ 2 ≤ h ∧ h ≤ 4) → Scalar (Fe s h)

def OddKernels : Prop :=
  ∀ s h, 2 ≤ s → ¬(s = 2 ∧ 1 ≤ h ∧ h ≤ 12) → Scalar (Fo s h)

theorem complete_of_cases (three : Lower 3)
    (localChecks : ∀ h, 3 ≤ h → h ≤ 12 → LocalBound h)
    (paymentChecks : ∀ h B, (h,B) ∈ Word.cases5 → h ≠ 1 →
      Word.search h B (Word.maxSize h) h (terminal h) = true)
    (even : EvenKernels) (odd : OddKernels) : Statement := by
  refine assemble three four_exception ?_ even odd
  intro h hh
  refine Payment.exception hh.1 ?_ (searched_of_cases h hh (paymentChecks h)) three
  by_cases h3 : 3 ≤ h
  · exact localChecks h h3 hh.2
  apply local_of_cert hh.2
  rcases show h = 1 ∨ h = 2 by omega with rfl|rfl
  · exact cert_one
  · exact local_two

end Myers
