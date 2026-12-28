module

public import Chord.ClosingReplay

@[expose] public section

namespace Chord.Closing
open RationalBounds

def belowRRRRTree : Tree := .split 1 (.split 2 (.split 0 (.split 1 (.leaf 3) (.split 2 (.split 0 (.leaf 3) (.leaf 2)) (.split 0 (.leaf 3) (.leaf 2)))) (.leaf 2)) (.split 0 (.split 1 (.leaf 3) (.split 2 (.split 0 (.leaf 3) (.leaf 2)) (.split 0 (.leaf 3) (.leaf 2)))) (.leaf 2))) (.leaf 2)

theorem belowRRRRCheck : belowRRRRTree.check (claim .below) (half (half (half (half (root .below) 0 true) 1 true) 2 true) 0 true) = true := by
  decide +kernel

end Chord.Closing
