module

public import Chord.ClosingBelow01
public import Chord.ClosingBelow02
public import Chord.ClosingBelow03
public import Chord.ClosingBelow04
public import Chord.ClosingBelow05
public import Chord.ClosingBelow06
public import Chord.ClosingBelow07
public import Chord.ClosingBelow08
public import Chord.ClosingBelow09
public import Chord.ClosingBelow10
public import Chord.ClosingBelow11
public import Chord.ClosingBelow12
public import Chord.ClosingBelow13
public import Chord.ClosingBelow14
public import Chord.ClosingBelow15
public import Chord.ClosingBelow16
public import Chord.ClosingBelow17
public import Chord.ClosingBelow18
public import Chord.ClosingBelow19
public import Chord.ClosingBelow20
public import Chord.ClosingBelow21
public import Chord.ClosingBelow22
public import Chord.ClosingBelow23
public import Chord.ClosingBelow24
public import Chord.ClosingBelow25
public import Chord.ClosingBelow26
public import Chord.ClosingBelow27
public import Chord.ClosingBelow28
public import Chord.ClosingBelow29
public import Chord.ClosingBelow30

@[expose] public section

namespace Chord.Closing
open RationalBounds

def belowTree : Tree := .split 0 (.split 1 (belowLLTree) (.split 2 (.split 0 (belowLRLLTree) (.split 1 (belowLRLRLTree) (.split 2 (belowLRLRRLTree) (belowLRLRRRTree)))) (.split 0 (belowLRRLTree) (.split 1 (belowLRRRLTree) (.split 2 (belowLRRRRLTree) (belowLRRRRRTree)))))) (.split 1 (belowRLTree) (.split 2 (.split 0 (.split 1 (belowRRLLLTree) (.split 2 (.split 0 (.split 1 (belowRRLLRLLLTree) (.split 2 (belowRRLLRLLRLTree) (belowRRLLRLLRRTree))) (belowRRLLRLRTree)) (.split 0 (.split 1 (belowRRLLRRLLTree) (.split 2 (belowRRLLRRLRLTree) (belowRRLLRRLRRTree))) (belowRRLLRRRTree)))) (belowRRLRTree)) (.split 0 (.split 1 (belowRRRLLTree) (.split 2 (.split 0 (.split 1 (belowRRRLRLLLTree) (.split 2 (belowRRRLRLLRLTree) (belowRRRLRLLRRTree))) (belowRRRLRLRTree)) (.split 0 (.split 1 (belowRRRLRRLLTree) (.split 2 (belowRRRLRRLRLTree) (belowRRRLRRLRRTree))) (belowRRRLRRRTree)))) (belowRRRRTree))))

theorem belowCheck : belowTree.check (claim .below) (root .below) = true :=
  Tree.check_split (Tree.check_split (belowLLCheck) (Tree.check_split (Tree.check_split (belowLRLLCheck) (Tree.check_split (belowLRLRLCheck) (Tree.check_split (belowLRLRRLCheck) (belowLRLRRRCheck)))) (Tree.check_split (belowLRRLCheck) (Tree.check_split (belowLRRRLCheck) (Tree.check_split (belowLRRRRLCheck) (belowLRRRRRCheck)))))) (Tree.check_split (belowRLCheck) (Tree.check_split (Tree.check_split (Tree.check_split (belowRRLLLCheck) (Tree.check_split (Tree.check_split (Tree.check_split (belowRRLLRLLLCheck) (Tree.check_split (belowRRLLRLLRLCheck) (belowRRLLRLLRRCheck))) (belowRRLLRLRCheck)) (Tree.check_split (Tree.check_split (belowRRLLRRLLCheck) (Tree.check_split (belowRRLLRRLRLCheck) (belowRRLLRRLRRCheck))) (belowRRLLRRRCheck)))) (belowRRLRCheck)) (Tree.check_split (Tree.check_split (belowRRRLLCheck) (Tree.check_split (Tree.check_split (Tree.check_split (belowRRRLRLLLCheck) (Tree.check_split (belowRRRLRLLRLCheck) (belowRRRLRLLRRCheck))) (belowRRRLRLRCheck)) (Tree.check_split (Tree.check_split (belowRRRLRRLLCheck) (Tree.check_split (belowRRRLRRLRLCheck) (belowRRRLRRLRRCheck))) (belowRRRLRRRCheck)))) (belowRRRRCheck))))

theorem closingBelow {v : Fin 3 → ℝ} (hv : inside (root .below) v)
    (hd : ¬(outside .below).eval v) : (conclusion .below).eval v :=
  (belowTree.sound belowCheck hv).resolve_left hd

end Chord.Closing
