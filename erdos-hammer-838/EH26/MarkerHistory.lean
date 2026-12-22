module

public import EH26.MarkerSlots

/-! Histories of the flattened questions recover the given
partitions exactly. -/

@[expose] public section
namespace EH26.Geo.Words.Game.Marker.Blocks
open EH25.Opt
variable {k s t x y : Nat} {H : Schedule k} {B : Blocks H}

theorem next_eq (hx : x ≤ B.last) (hy : y ≤ B.last)
    (e : B.block s x = B.block s y) (hs : s < H.slots)
    (h : ∀ t, H.clock.slot t = s → B.answers t x = B.answers t y) :
    B.block (s+1) x = B.block (s+1) y := by
  apply Classical.byContradiction
  intro ne
  let t := H.time s (B.block s x)
  have bound := B.small _ hs _ hx
  have st : H.clock.slot t = s := Schedule.slot_time s bound
  have px : 0 < B.answers t x := by
    apply reached.mpr
    rw [Reached,st]
    exact ⟨hs,Schedule.index_time s bound,y,hy,e,ne⟩
  have py : 0 < B.answers t y := (along px hx).mpr (by rwa [st])
  have eq := h t st
  rw [value px,value py,st] at eq
  omega

theorem past_eq (hx : x ≤ B.last) (hy : y ≤ B.last) (hs : s ≤ H.slots)
    (lt : H.clock.slot t < s) (h : B.block s x = B.block s y) :
    B.answers t x = B.answers t y := by
  have first := B.refines _ s (Nat.le_of_lt lt) hs _ hx _ hy h
  have last := B.refines _ s (Nat.succ_le_of_lt lt) hs _ hx _ hy h
  by_cases px : 0 < B.answers t x
  · have py := (along px hx).mpr first
    rw [value px,value py,last]
  · have off : ¬0 < B.answers t y := fun p => px ((along p hy).mpr first.symm)
    omega

theorem recorded (hx : x ≤ B.last) (hy : y ≤ B.last) (hs : s ≤ H.slots) :
    B.block s x = B.block s y ↔ ∀ t, H.clock.slot t < s → B.answers t x = B.answers t y := by
  refine ⟨fun h _ lt => past_eq hx hy hs lt h,?_⟩
  induction s with
  | zero => exact fun _ => B.root _ hx _ hy
  | succ s ih =>
    intro h
    exact next_eq hx hy (ih (by omega) (fun t lt => h t (by omega))) hs
      (fun t e => h t (by omega))

theorem flat {u : Nat} (lt : u < t) (e : H.clock.slot u = H.clock.slot t)
    (p : 0 < B.answers t x) : B.answers u x = 0 := by
  apply Nat.eq_zero_of_not_pos
  intro q
  have a := (reached.mp q).2.1
  rw [e] at a
  exact Nat.ne_of_lt lt (Schedule.identify e (a.trans (reached.mp p).2.1.symm))

theorem active (hx : x ≤ B.last) (hy : y ≤ B.last) (p : 0 < B.answers t x) :
    0 < B.answers t y ↔ SamePast B.answers t x y := by
  have hs := Nat.le_of_lt (reached.mp p).1
  rw [along p hx,recorded hx hy hs]
  constructor
  · intro h i lt
    rcases Nat.eq_or_lt_of_le (H.clock.mono i t (Nat.le_of_lt lt) (timed p)) with eq|earlier
    · have q := (along p hx).mpr ((recorded hx hy hs).mpr h)
      rw [flat lt eq p,flat lt eq q]
    · exact h i earlier
  · exact fun h _ lt => h _ (Schedule.earlier lt)

theorem splits (hx : x ≤ B.last) (p : 0 < B.answers t x) :
    ∃ y ≤ B.last, 0 < B.answers t y ∧ B.answers t x ≠ B.answers t y := by
  obtain ⟨y,hy,e,ne⟩ := (reached.mp p).2.2
  have q := (along p hx).mpr e
  refine ⟨y,hy,q,?_⟩
  rw [value p,value q]
  omega

end EH26.Geo.Words.Game.Marker.Blocks
