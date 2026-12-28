module

public import Chord.ClosingReplay

@[expose] public section

namespace Chord.Closing
open RationalBounds

def oneRTree : Tree := .split 0 (.split 1 (.split 2 (.split 0 (.leaf 7) (.leaf 7)) (.leaf 15)) (.leaf 7)) (.split 1 (.split 2 (.split 0 (.split 1 (.leaf 7) (.leaf 7)) (.split 1 (.split 2 (.split 0 (.leaf 7) (.split 1 (.leaf 7) (.leaf 7))) (.leaf 15)) (.leaf 7))) (.leaf 15)) (.leaf 7))

theorem oneRCheck : oneRTree.check (claim .one) (half (root .one) 1 true) = true := by
  decide +kernel

end Chord.Closing
