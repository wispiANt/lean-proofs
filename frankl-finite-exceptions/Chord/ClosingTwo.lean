module

public import Chord.ClosingReplay

@[expose] public section

namespace Chord.Closing
open RationalBounds

def twoTree : Tree := .split 1 (.split 0 (.split 1 (.split 2 (.split 0 (.split 1 (.leaf 7) (.leaf 7)) (.split 1 (.split 2 (.split 0 (.leaf 7) (.split 1 (.leaf 7) (.leaf 7))) (.leaf 15)) (.leaf 7))) (.leaf 15)) (.split 2 (.split 0 (.leaf 7) (.split 1 (.leaf 7) (.leaf 7))) (.leaf 15))) (.split 1 (.split 2 (.split 0 (.split 1 (.split 2 (.split 0 (.split 1 (.leaf 3) (.leaf 7)) (.leaf 3)) (.leaf 15)) (.split 2 (.split 0 (.split 1 (.leaf 7) (.leaf 7)) (.split 1 (.leaf 3) (.split 2 (.leaf 7) (.leaf 15)))) (.leaf 15))) (.split 1 (.leaf 3) (.leaf 3))) (.leaf 15)) (.split 2 (.split 0 (.split 1 (.split 2 (.split 0 (.leaf 7) (.split 1 (.leaf 7) (.leaf 7))) (.leaf 15)) (.leaf 7)) (.split 1 (.split 2 (.split 0 (.split 1 (.leaf 3) (.leaf 3)) (.leaf 3)) (.leaf 15)) (.split 2 (.split 0 (.split 1 (.leaf 7) (.leaf 7)) (.split 1 (.leaf 3) (.leaf 3))) (.leaf 15)))) (.leaf 15)))) (.split 0 (.split 1 (.leaf 7) (.leaf 7)) (.split 1 (.split 2 (.split 0 (.leaf 7) (.split 1 (.leaf 7) (.leaf 7))) (.leaf 15)) (.leaf 7)))

theorem twoCheck : twoTree.check (claim .two) (root .two) = true := by
  decide +kernel

theorem closingTwo {v : Fin 3 → ℝ} (hv : inside (root .two) v)
    (hd : ¬(outside .two).eval v) : (conclusion .two).eval v :=
  (twoTree.sound twoCheck hv).resolve_left hd

end Chord.Closing
