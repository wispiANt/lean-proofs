module

public import Chord.ClosingReplay

@[expose] public section

namespace Chord.Closing
open RationalBounds

def belowLRLRLTree : Tree := .split 2 (.split 0 (.leaf 3) (.split 1 (.leaf 3) (.split 2 (.split 0 (.leaf 3) (.leaf 3)) (.split 0 (.leaf 3) (.leaf 3))))) (.split 0 (.leaf 3) (.split 1 (.leaf 3) (.split 2 (.split 0 (.leaf 3) (.leaf 3)) (.split 0 (.leaf 3) (.leaf 3)))))

theorem belowLRLRLCheck : belowLRLRLTree.check (claim .below) (half (half (half (half (half (root .below) 0 false) 1 true) 2 false) 0 true) 1 false) = true := by
  decide +kernel

end Chord.Closing
