module

public import BM.Statement
public import BM.CompileTables

@[expose] public section

/-! At one position only unordered pairs of distinct labels
need a bit. Across positions only earlier/later pairs of repeated labels
need a bit. Recover all reversed comparisons by transposition. -/
namespace BM.Compile
open EH25.SweepOnline
variable {c r : Nat}

def cell (a b : Name c r) : Cell c r := (label a,label b,ord a b)

theorem swap_cell (a b : Name c r) : swapCell (cell a b) = cell b a := by
  rcases a with i|⟨i,x⟩ <;> rcases b with j|⟨j,y⟩ <;> simp [swapCell,cell,ord]
  rcases Nat.lt_trichotomy x y with h|rfl|h
  · rw [Nat.compare_eq_lt.mpr h,Nat.compare_eq_gt.mpr h]; rfl
  · simp
  rw [Nat.compare_eq_gt.mpr h,Nat.compare_eq_lt.mpr h]; rfl

theorem forward (a b : Name c r) :
    keep (cell a b) = true ∨ keep (cell b a) = true ∨ a = b := by
  rcases a with i|⟨i,x⟩ <;> rcases b with j|⟨j,y⟩
  · simp [keep,cell,label,number,ord]; grind
  · simp [keep,cell,label,number,ord]; grind
  · simp [keep,cell,label,number,ord]; grind
  rcases Nat.lt_trichotomy x y with h|rfl|h
  · left; simp [cell,label,ord,Nat.compare_eq_lt.mpr h,keep]
  · simp [cell,label,ord,keep,number]; omega
  right; left; simp [cell,label,ord,Nat.compare_eq_lt.mpr h,keep]

theorem diagonal (a : Name c r) : keep (cell a a) = false := by
  rcases a with i|⟨i,x⟩ <;> simp [cell,ord,keep]

theorem reduced_cover {t : Table c r} (ht : Valid t) :
    ∃ s ∈ reduced c r, Valid s ∧ above s = above t := by
  obtain ⟨g,m,h⟩ := maps_mem [true,false] (by intro b; cases b <;> simp)
    ((cells c r).filter keep) t
  have ok (a b : Name c r) (k : keep (cell a b)) : g (cell a b) = above t a b :=
    h _ (List.mem_filter.mpr ⟨all_cells _,k⟩)
  have eq : above (readTable g) = above t := by
    funext a b
    change readTable g (cell a b) = _
    rw [readTable,swap_cell]
    split
    next k => exact ok a b k
    next n =>
      split
      next k =>
        rw [ok b a k]
        have ne : a ≠ b := by rintro rfl; simp [diagonal] at k
        have := ht.total a b
        have bad (ab : above t a b) (ba : above t b a) : False := by
          have := ht.trans a b a ab ba
          simp [ht.irrefl] at this
        grind
      next z =>
        have same := ((forward a b).resolve_left n).resolve_left z
        subst b
        exact (ht.irrefl a).symm
  refine ⟨_,List.mem_map.mpr ⟨g,m,rfl⟩,?_,eq⟩
  constructor
  · rw [eq]; exact ht.irrefl
  · rw [eq]; exact ht.total
  · rw [eq]; exact ht.trans
end BM.Compile
