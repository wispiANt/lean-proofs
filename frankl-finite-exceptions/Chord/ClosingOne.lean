module

public import Chord.ClosingOne01
public import Chord.ClosingOne02
public import Chord.ClosingOne03

@[expose] public section

namespace Chord.Closing
open RationalBounds

def oneTree : Tree := .split 1 (.split 0 (oneLLTree) (oneLRTree)) (oneRTree)

theorem oneCheck : oneTree.check (claim .one) (root .one) = true :=
  Tree.check_split (Tree.check_split (oneLLCheck) (oneLRCheck)) (oneRCheck)

theorem closingOne {v : Fin 3 → ℝ} (hv : inside (root .one) v)
    (hd : ¬(outside .one).eval v) : (conclusion .one).eval v :=
  (oneTree.sound oneCheck hv).resolve_left hd

end Chord.Closing
