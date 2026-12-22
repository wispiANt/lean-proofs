module

public import EH25.OptTheorem

/-!
A stopping rule requiring positive certificates only for families close
enough to give the extraction inequality. The negative test must still
recognize every unmarked family. Both streams can run for bounded time
even if some marked families never receive a positive certificate.
-/

@[expose] public section
namespace EH25.Opt.Side
open Erdos838 Erdos838.Core

/-- Classical choice appears only in the erased termination argument.
The computation simply tests 0,1,2,... in order. -/
def scan (test : Nat → Bool) (h : ∃ n, test n = true)
    (i : Nat) (hi : i ≤ Classical.choose h) : {n : Nat // test n = true} :=
  if e : test i = true then ⟨i,e⟩
  else scan test h (i+1) (by
    have : i ≠ Classical.choose h := by
      intro q
      exact e (q.symm ▸ Classical.choose_spec h)
    omega)
termination_by Classical.choose h - i
decreasing_by
  have : i ≠ Classical.choose h := by
    intro q
    exact e (q.symm ▸ Classical.choose_spec h)
  omega

end EH25.Opt.Side
