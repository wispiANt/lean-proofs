module

public import Chord.ClosingReplay

@[expose] public section

namespace Chord.Closing
open RationalBounds

def zeroRRRTree : Tree := .split 0 (.split 1 (.split 2 (.split 0 (.leaf 3) (.split 1 (.leaf 3) (.split 2 (.leaf 3) (.leaf 3)))) (.split 0 (.leaf 3) (.split 1 (.leaf 3) (.split 2 (.split 0 (.leaf 3) (.leaf 3)) (.split 0 (.leaf 3) (.leaf 3)))))) (.split 2 (.split 0 (.split 1 (.split 2 (.leaf 3) (.leaf 3)) (.split 2 (.split 0 (.leaf 3) (.leaf 3)) (.split 0 (.leaf 3) (.leaf 3)))) (.split 1 (.split 2 (.split 0 (.leaf 3) (.leaf 3)) (.split 0 (.leaf 3) (.leaf 3))) (.split 2 (.split 0 (.split 1 (.leaf 3) (.leaf 0)) (.leaf 0)) (.split 0 (.split 1 (.leaf 3) (.leaf 0)) (.leaf 0))))) (.split 0 (.split 1 (.split 2 (.split 0 (.leaf 3) (.leaf 3)) (.split 0 (.leaf 3) (.leaf 3))) (.split 2 (.split 0 (.leaf 3) (.split 1 (.leaf 3) (.leaf 3))) (.split 0 (.leaf 3) (.split 1 (.leaf 3) (.split 2 (.leaf 3) (.split 0 (.leaf 3) (.leaf 3))))))) (.split 1 (.split 2 (.split 0 (.leaf 3) (.split 1 (.leaf 3) (.leaf 3))) (.split 0 (.leaf 3) (.split 1 (.leaf 3) (.split 2 (.leaf 3) (.split 0 (.leaf 3) (.leaf 0)))))) (.split 2 (.split 0 (.split 1 (.split 2 (.leaf 3) (.leaf 3)) (.leaf 0)) (.leaf 0)) (.split 0 (.split 1 (.split 2 (.split 0 (.leaf 3) (.leaf 0)) (.split 0 (.leaf 3) (.leaf 0))) (.leaf 0)) (.leaf 0))))))) (.split 1 (.split 2 (.split 0 (.split 1 (.leaf 3) (.split 2 (.split 0 (.leaf 3) (.leaf 2)) (.split 0 (.leaf 3) (.leaf 2)))) (.leaf 2)) (.split 0 (.split 1 (.leaf 3) (.split 2 (.split 0 (.leaf 3) (.leaf 2)) (.split 0 (.leaf 3) (.leaf 2)))) (.leaf 2))) (.leaf 2))

theorem zeroRRRCheck : zeroRRRTree.check (claim .zero) (half (half (half (root .zero) 0 true) 1 true) 2 true) = true := by
  decide +kernel

end Chord.Closing
