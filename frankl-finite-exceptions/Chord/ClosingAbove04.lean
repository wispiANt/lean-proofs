module

public import Chord.ClosingReplay

@[expose] public section

namespace Chord.Closing
open RationalBounds

def aboveRLRTree : Tree := .split 1 (.split 0 (.leaf 15) (.leaf 15)) (.split 0 (.split 2 (.split 1 (.leaf 15) (.split 0 (.leaf 15) (.leaf 15))) (.leaf 15)) (.leaf 15))

theorem aboveRLRCheck : aboveRLRTree.check (claim .above) (half (half (half (root .above) 1 true) 0 false) 2 true) = true := by
  decide +kernel

end Chord.Closing
