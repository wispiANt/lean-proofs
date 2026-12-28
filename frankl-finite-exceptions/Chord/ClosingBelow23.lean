module

public import Chord.ClosingReplay

@[expose] public section

namespace Chord.Closing
open RationalBounds

def belowRRRLRLLRLTree : Tree := .split 0 (.split 1 (.split 2 (.split 0 (.leaf 3) (.leaf 3)) (.split 0 (.leaf 3) (.leaf 3))) (.split 2 (.split 0 (.split 1 (.leaf 3) (.split 2 (.split 0 (.leaf 3) (.leaf 3)) (.split 0 (.leaf 3) (.leaf 3)))) (.split 1 (.leaf 3) (.split 2 (.split 0 (.leaf 3) (.leaf 3)) (.split 0 (.leaf 3) (.leaf 3))))) (.split 0 (.split 1 (.leaf 3) (.split 2 (.split 0 (.leaf 3) (.leaf 3)) (.split 0 (.leaf 3) (.leaf 3)))) (.split 1 (.leaf 3) (.split 2 (.split 0 (.leaf 3) (.leaf 3)) (.split 0 (.leaf 3) (.leaf 3))))))) (.split 1 (.split 2 (.split 0 (.leaf 3) (.leaf 3)) (.split 0 (.leaf 3) (.leaf 3))) (.split 2 (.split 0 (.split 1 (.split 2 (.leaf 3) (.leaf 3)) (.split 2 (.split 0 (.leaf 3) (.leaf 3)) (.split 0 (.leaf 3) (.leaf 3)))) (.split 1 (.split 2 (.split 0 (.leaf 3) (.leaf 3)) (.split 0 (.leaf 3) (.leaf 3))) (.leaf 0))) (.split 0 (.split 1 (.split 2 (.leaf 3) (.leaf 3)) (.split 2 (.split 0 (.leaf 3) (.leaf 3)) (.split 0 (.leaf 3) (.leaf 3)))) (.split 1 (.split 2 (.split 0 (.leaf 3) (.leaf 3)) (.split 0 (.leaf 3) (.leaf 3))) (.leaf 0)))))

theorem belowRRRLRLLRLCheck : belowRRRLRLLRLTree.check (claim .below) (half (half (half (half (half (half (half (half (half (root .below) 0 true) 1 true) 2 true) 0 false) 1 true) 2 false) 0 false) 1 true) 2 false) = true := by
  decide +kernel

end Chord.Closing
