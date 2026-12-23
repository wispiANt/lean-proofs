module

public import RainbowP5.Raw

@[expose] public section
namespace RainbowP5

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def checkRow (c : Color) (x y : Raw) :=
  !(side x y c && side y x c) || permits c (compress x) (compress y)

private theorem row0 : ∀ x y, checkRow 0 x y := by decide +kernel
private theorem row1 : ∀ x y, checkRow 1 x y := by decide +kernel
private theorem row2 : ∀ x y, checkRow 2 x y := by decide +kernel
private theorem row3 : ∀ x y, checkRow 3 x y := by decide +kernel

theorem compression (c : Color) (x y : Raw)
    (hx : side x y c) (hy : side y x c) : permits c (compress x) (compress y) := by
  have h : checkRow c x y := by
    have cases4 : ∀ i : Color, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
    rcases cases4 c with rfl|rfl|rfl|rfl
    · exact row0 x y
    · exact row1 x y
    · exact row2 x y
    · exact row3 x y
  simpa [checkRow,hx,hy] using h

end RainbowP5
