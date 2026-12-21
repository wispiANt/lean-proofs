module

public import TreeSwitchZero.Batch15
public import TreeSwitchZero.Batch16
public import TreeSwitchZero.Batch17
public import TreeSwitchZero.Batch18

@[expose] public section


/-! All admissible orders through eighteen. The only larger cases left
by the trace and credit bounds are nineteen, twenty and twenty-two. -/
namespace TreeSwitchZero.Enumeration
open CensusCheck

theorem through18 {n : ℕ} (lo : 3 ≤ n) (hi : n ≤ 18) : TailCase n := by
  intro t ht hs hp hd
  rcases le_or_gt n 14 with h | h
  · exact through14 lo h t ht hs hp
  have : n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 := by omega
  rcases this with rfl|rfl|rfl|rfl
  · exact order15 t ht hs hp
  · exact order16 t ht hs hp
  · exact order17 t ht hs (golden_dvd (Or.inl rfl) t hp)
  · exact order18 t ht hs (hd rfl)

theorem covers_of_last (nineteen : OrderCheck 19) (twenty : GoldenCheck 20)
    (last : OrderCheck 22) : Covers representatives := by
  apply covers_of_tail
  intro n lo hi skip
  rcases le_or_gt n 18 with h | h
  · exact through18 (by omega) h
  have : n = 19 ∨ n = 20 ∨ n = 22 := by omega
  intro t ht hs hp _
  rcases this with rfl|rfl|rfl
  · exact nineteen t ht hs hp
  · exact twenty t ht hs (golden_dvd (Or.inr rfl) t hp)
  · exact last t ht hs hp

end TreeSwitchZero.Enumeration
