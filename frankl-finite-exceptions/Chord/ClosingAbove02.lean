module

public import Chord.ClosingReplay

@[expose] public section

namespace Chord.Closing
open RationalBounds

def aboveRLLLTree : Tree := .split 0 (.split 2 (.split 1 (.split 0 (.leaf 3) (.leaf 3)) (.split 0 (.leaf 3) (.leaf 3))) (.leaf 15)) (.split 2 (.split 1 (.split 0 (.leaf 3) (.leaf 7)) (.split 0 (.split 2 (.split 1 (.leaf 3) (.split 0 (.leaf 3) (.leaf 3))) (.leaf 15)) (.split 2 (.split 1 (.leaf 7) (.split 0 (.leaf 3) (.leaf 3))) (.leaf 15)))) (.leaf 15))

theorem aboveRLLLCheck : aboveRLLLTree.check (claim .above) (half (half (half (half (root .above) 1 true) 0 false) 2 false) 1 false) = true := by
  decide +kernel

end Chord.Closing
