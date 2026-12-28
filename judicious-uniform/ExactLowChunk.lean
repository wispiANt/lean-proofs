module

public import BlockCertificate

@[expose] public section

namespace TwoColours.Cells.LowChunk

/-- Evaluate disjoint parts separately so kernel memory can be reclaimed. -/
def part {α : Type} (xs : List α) (p : α → Bool) (i n : ℕ) :=
  ((xs.drop i).take n).all p

theorem more {α : Type} {xs : List α} {p : α → Bool} {i n : ℕ}
    (a : part xs p i n = true) (b : ((xs.drop (i+n)).all p) = true) :
    (xs.drop i).all p = true := by
  have h := List.take_append_drop n (xs.drop i)
  rw [← h,List.all_append,List.drop_drop]
  rw [Bool.and_eq_true]
  exact ⟨a,b⟩

theorem done {α : Type} {xs : List α} {p : α → Bool}
    (a : (xs.drop 0).all p = true) : xs.all p = true := by simpa using a

end TwoColours.Cells.LowChunk
