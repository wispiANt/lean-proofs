module

public import Chord.ClosingReplay

@[expose] public section

namespace Chord.Closing
open RationalBounds

def zeroRLTree : Tree := .split 2 (.split 0 (.leaf 3) (.split 1 (.leaf 3) (.split 2 (.split 0 (.leaf 3) (.leaf 3)) (.split 0 (.leaf 3) (.leaf 3))))) (.split 0 (.split 1 (.leaf 3) (.split 2 (.leaf 3) (.split 0 (.leaf 3) (.leaf 3)))) (.split 1 (.leaf 3) (.split 2 (.split 0 (.leaf 3) (.leaf 3)) (.split 0 (.leaf 3) (.leaf 3)))))

theorem zeroRLCheck : zeroRLTree.check (claim .zero) (half (half (root .zero) 0 true) 1 false) = true := by
  decide +kernel

end Chord.Closing
