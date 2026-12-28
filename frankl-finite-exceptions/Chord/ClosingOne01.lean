module

public import Chord.ClosingReplay

@[expose] public section

namespace Chord.Closing
open RationalBounds

def oneLLTree : Tree := .split 1 (.split 2 (.split 0 (.split 1 (.split 2 (.split 0 (.split 1 (.leaf 7) (.leaf 7)) (.split 1 (.leaf 7) (.leaf 7))) (.leaf 15)) (.split 2 (.split 0 (.leaf 7) (.leaf 7)) (.leaf 15))) (.split 1 (.split 2 (.split 0 (.split 1 (.split 2 (.split 0 (.leaf 7) (.leaf 7)) (.leaf 15)) (.leaf 7)) (.split 1 (.split 2 (.split 0 (.split 1 (.leaf 7) (.leaf 7)) (.split 1 (.split 2 (.leaf 7) (.leaf 7)) (.leaf 7))) (.leaf 15)) (.split 2 (.split 0 (.leaf 7) (.split 1 (.leaf 7) (.leaf 7))) (.leaf 15)))) (.leaf 15)) (.split 2 (.split 0 (.split 1 (.leaf 7) (.leaf 7)) (.split 1 (.split 2 (.split 0 (.leaf 7) (.leaf 7)) (.leaf 15)) (.leaf 7))) (.leaf 15)))) (.leaf 15)) (.split 2 (.split 0 (.split 1 (.leaf 7) (.leaf 7)) (.split 1 (.split 2 (.split 0 (.leaf 7) (.split 1 (.leaf 7) (.leaf 7))) (.leaf 15)) (.leaf 7))) (.leaf 15))

theorem oneLLCheck : oneLLTree.check (claim .one) (half (half (root .one) 1 false) 0 false) = true := by
  decide +kernel

end Chord.Closing
