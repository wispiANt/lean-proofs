module

public import BM
public import BM.Bridge

@[expose] public section

namespace BM.Rational

/-- Question 2. The algorithm answers yes exactly for Erdős–Szekeres families. -/
theorem decidability (a : Input) : decideES a = true ↔ a.erdosSzekeres :=
  (BM.question2 a).trans (presentation a).symm

end BM.Rational
