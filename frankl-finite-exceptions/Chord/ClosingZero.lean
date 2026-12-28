module

public import Chord.ClosingZero01
public import Chord.ClosingZero02
public import Chord.ClosingZero03
public import Chord.ClosingZero04

@[expose] public section

namespace Chord.Closing
open RationalBounds

def zeroTree : Tree := .split 0 (zeroLTree) (.split 1 (zeroRLTree) (.split 2 (zeroRRLTree) (zeroRRRTree)))

theorem zeroCheck : zeroTree.check (claim .zero) (root .zero) = true :=
  Tree.check_split (zeroLCheck) (Tree.check_split (zeroRLCheck) (Tree.check_split (zeroRRLCheck) (zeroRRRCheck)))

theorem closingZero {v : Fin 3 → ℝ} (hv : inside (root .zero) v)
    (hd : ¬(outside .zero).eval v) : (conclusion .zero).eval v :=
  (zeroTree.sound zeroCheck hv).resolve_left hd

end Chord.Closing
