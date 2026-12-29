module

public import Myers.Induction
public import Myers.KFour

@[expose] public section

namespace Myers

theorem four_exception (h : ℕ) (hh : 2 ≤ h ∧ h ≤ 4) : AtLine 4 h := by
  intro n π hn
  exact K4.exception π h hh hn (lower_two.lines (by decide) π)

end Myers
