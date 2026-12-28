module

public import Chord.ClosingAbove01
public import Chord.ClosingAbove02
public import Chord.ClosingAbove03
public import Chord.ClosingAbove04
public import Chord.ClosingAbove05

@[expose] public section

namespace Chord.Closing
open RationalBounds

def aboveTree : Tree := .split 1 (aboveLTree) (.split 0 (.split 2 (.split 1 (aboveRLLLTree) (aboveRLLRTree)) (aboveRLRTree)) (aboveRRTree))

theorem aboveCheck : aboveTree.check (claim .above) (root .above) = true :=
  Tree.check_split (aboveLCheck) (Tree.check_split (Tree.check_split (Tree.check_split (aboveRLLLCheck) (aboveRLLRCheck)) (aboveRLRCheck)) (aboveRRCheck))

theorem closingAbove {v : Fin 3 → ℝ} (hv : inside (root .above) v)
    (hd : ¬(outside .above).eval v) : (conclusion .above).eval v :=
  (aboveTree.sound aboveCheck hv).resolve_left hd

end Chord.Closing
