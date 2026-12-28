module

public import Chord.ClosingReplay

@[expose] public section

namespace Chord.Closing
open RationalBounds

def zeroLTree : Tree := .split 1 (.split 2 (.split 0 (.leaf 3) (.leaf 3)) (.split 0 (.leaf 3) (.leaf 3))) (.split 2 (.split 0 (.leaf 3) (.split 1 (.leaf 3) (.split 2 (.split 0 (.leaf 3) (.leaf 3)) (.split 0 (.leaf 3) (.leaf 3))))) (.split 0 (.leaf 3) (.split 1 (.leaf 3) (.split 2 (.split 0 (.leaf 3) (.leaf 3)) (.split 0 (.leaf 3) (.leaf 3))))))

theorem zeroLCheck : zeroLTree.check (claim .zero) (half (root .zero) 0 false) = true := by
  decide +kernel

end Chord.Closing
