module

public import Chord.ClosingReplay

@[expose] public section

namespace Chord.Closing
open RationalBounds

def aboveLTree : Tree := .split 0 (.split 2 (.split 1 (.split 0 (.leaf 3) (.leaf 3)) (.split 0 (.split 2 (.leaf 3) (.leaf 15)) (.split 2 (.split 1 (.leaf 3) (.split 0 (.leaf 3) (.leaf 3))) (.leaf 15)))) (.leaf 15)) (.split 2 (.split 1 (.leaf 7) (.split 0 (.leaf 7) (.leaf 7))) (.leaf 15))

theorem aboveLCheck : aboveLTree.check (claim .above) (half (root .above) 1 false) = true := by
  decide +kernel

end Chord.Closing
