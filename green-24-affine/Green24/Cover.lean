module

public import Green24.Close

@[expose] public section

namespace Green24.Run

/-- Half-open majority ranges for each minority size. -/
theorem cover
    (b2 : Block 2 13 200)
    (b3 : Block 3 12 240)
    (b4 : Block 4 11 180)
    (b5 : Block 5 10 144)
    (b6 : Block 6 9 120)
    (b7 : Block 7 11 103)
    (b8 : Block 8 12 90)
    (b9 : Block 9 14 80)
    (b10 : Block 10 15 72)
    (b11 : Block 11 17 66)
    (b12 : Block 12 18 60)
    (b13 : Block 13 20 56)
    (b14 : Block 14 21 52)
    (b15 : Block 15 23 48)
    (b16 : Block 16 24 45)
    (b17 : Block 17 26 43)
    (b18 : Block 18 27 40)
    (b19 : Block 19 29 38)
    (b20 : Block 20 30 36)
    (b21 : Block 21 32 35)
    : Coverage := by
  intro c d lo dp hi ratio small
  unfold Large at small
  rcases (show d=2 ∨ d=3 ∨ d=4 ∨ d=5 ∨ d=6 ∨ d=7 ∨ d=8 ∨ d=9 ∨ d=10 ∨ d=11 ∨ d=12 ∨ d=13 ∨ d=14 ∨ d=15 ∨ d=16 ∨ d=17 ∨ d=18 ∨ d=19 ∨ d=20 ∨ d=21 by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact b2 c (by omega) (by omega)
  · exact b3 c (by omega) (by omega)
  · exact b4 c (by omega) (by omega)
  · exact b5 c (by omega) (by omega)
  · exact b6 c (by omega) (by omega)
  · exact b7 c (by omega) (by omega)
  · exact b8 c (by omega) (by omega)
  · exact b9 c (by omega) (by omega)
  · exact b10 c (by omega) (by omega)
  · exact b11 c (by omega) (by omega)
  · exact b12 c (by omega) (by omega)
  · exact b13 c (by omega) (by omega)
  · exact b14 c (by omega) (by omega)
  · exact b15 c (by omega) (by omega)
  · exact b16 c (by omega) (by omega)
  · exact b17 c (by omega) (by omega)
  · exact b18 c (by omega) (by omega)
  · exact b19 c (by omega) (by omega)
  · exact b20 c (by omega) (by omega)
  · exact b21 c (by omega) (by omega)

end Green24.Run
