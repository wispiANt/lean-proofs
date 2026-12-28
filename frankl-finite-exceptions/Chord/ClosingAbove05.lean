module

public import Chord.ClosingReplay

@[expose] public section

namespace Chord.Closing
open RationalBounds

def aboveRRTree : Tree := .split 2 (.split 1 (.split 0 (.split 2 (.split 1 (.leaf 7) (.leaf 7)) (.leaf 15)) (.leaf 7)) (.split 0 (.split 2 (.split 1 (.split 0 (.leaf 7) (.leaf 7)) (.split 0 (.leaf 7) (.leaf 0))) (.leaf 15)) (.leaf 0))) (.split 1 (.leaf 15) (.leaf 15))

theorem aboveRRCheck : aboveRRTree.check (claim .above) (half (half (root .above) 1 true) 0 true) = true := by
  decide +kernel

end Chord.Closing
