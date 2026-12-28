module

public import Chord.ClosingReplay

@[expose] public section

namespace Chord.Closing
open RationalBounds

def belowLLTree : Tree := .split 2 (.split 0 (.leaf 3) (.split 1 (.leaf 3) (.split 2 (.leaf 3) (.split 0 (.leaf 3) (.leaf 3))))) (.split 0 (.leaf 3) (.split 1 (.leaf 3) (.split 2 (.split 0 (.leaf 3) (.leaf 3)) (.split 0 (.leaf 3) (.leaf 3)))))

theorem belowLLCheck : belowLLTree.check (claim .below) (half (half (root .below) 0 false) 1 false) = true := by
  decide +kernel

end Chord.Closing
