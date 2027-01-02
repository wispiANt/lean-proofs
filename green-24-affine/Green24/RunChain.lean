module

public import Green24.FiniteRun

@[expose] public section

namespace Green24.Run

def Verified (d c : Nat) := ∀ p : Bool, ∃ tape, scan p c d tape = true

theorem both {d c : Nat}
    (one : ∃ tape, scan false c d tape = true)
    (two : ∃ tape, scan true c d tape = true) : Verified d c := by
  intro p
  cases p
  · exact one
  · exact two

def Block (d lo hi : Nat) := ∀ c, lo ≤ c → c < hi → Verified d c

theorem empty (d lo : Nat) : Block d lo lo := by intro c a b; omega

theorem cons {d lo hi : Nat} (a : Verified d lo) (b : Block d (lo+1) hi) : Block d lo hi := by
  intro c l h
  by_cases e : lo=c
  · rw [← e]; exact a
  exact b c (by omega) h

theorem join {d lo mid hi : Nat} (a : Block d lo mid) (b : Block d mid hi) : Block d lo hi := by
  intro c l h
  by_cases e : c < mid
  · exact a c l e
  exact b c (by omega) h

end Green24.Run
