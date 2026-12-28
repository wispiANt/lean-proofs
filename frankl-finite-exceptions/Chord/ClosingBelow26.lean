module

public import Chord.ClosingReplay

@[expose] public section

namespace Chord.Closing
open RationalBounds

def belowRRRLRRLLTree : Tree := .split 2 (.split 0 (.split 1 (.leaf 3) (.split 2 (.split 0 (.leaf 3) (.leaf 3)) (.split 0 (.leaf 3) (.leaf 3)))) (.split 1 (.leaf 3) (.split 2 (.split 0 (.leaf 3) (.leaf 3)) (.split 0 (.leaf 3) (.leaf 3))))) (.split 0 (.split 1 (.leaf 3) (.split 2 (.split 0 (.leaf 3) (.leaf 3)) (.split 0 (.leaf 3) (.leaf 3)))) (.split 1 (.leaf 3) (.split 2 (.split 0 (.leaf 3) (.leaf 3)) (.split 0 (.leaf 3) (.leaf 3)))))

theorem belowRRRLRRLLCheck : belowRRRLRRLLTree.check (claim .below) (half (half (half (half (half (half (half (half (root .below) 0 true) 1 true) 2 true) 0 false) 1 true) 2 true) 0 false) 1 false) = true := by
  decide +kernel

end Chord.Closing
