module

public import EH26.ProductCalendar

/-! Renumber the positive child replies by the number of leaves in
positive children up to that child. The resulting digit never exceeds
the alphabet size and still distinguishes all incident markers. -/

@[expose] public section
namespace EH26.Geo.Words.Game
open EH25.Opt

def digit (b : Nat) (q : Nat → Nat) (x : Nat) :=
  (List.range b).countP (fun y => decide (0 < q y ∧ q y ≤ q x))

variable {b x y : Nat} {q : Nat → Nat}

theorem digit_bound (b : Nat) (q : Nat → Nat) (x : Nat) : digit b q x ≤ b := by
  simpa only [List.length_range,digit] using (List.countP_le_length (l:=List.range b)
    (p:=fun y => decide (0 < q y ∧ q y ≤ q x)))

theorem digit_pos (hx : x < b) : 0 < digit b q x ↔ 0 < q x := by
  rw [digit,List.countP_pos_iff]
  constructor
  · rintro ⟨y,_,e⟩
    have h := of_decide_eq_true e
    omega
  · intro h
    exact ⟨x,List.mem_range.mpr hx,decide_eq_true ⟨h,Nat.le_refl _⟩⟩

theorem digit_mono (b : Nat) (h : q x ≤ q y) : digit b q x ≤ digit b q y := by
  apply List.countP_mono_left
  intro z _ hz
  have := of_decide_eq_true hz
  exact decide_eq_true (by omega)

theorem digit_strict (hy : y < b) (h : q x < q y) : digit b q x < digit b q y := by
  apply EH25.SweepOrder.count_strict (x:=y) _ (List.mem_range.mpr hy)
  · simp; omega
  · simp; omega
  · intro z hz
    have := of_decide_eq_true hz
    exact decide_eq_true (by omega)

theorem digit_lt (hy : y < b) : digit b q x < digit b q y ↔ q x < q y := by
  constructor
  · intro p
    exact Nat.lt_of_not_ge fun e => Nat.not_le_of_lt p (digit_mono b e)
  · exact digit_strict hy

theorem digit_eq (hx : x < b) (hy : y < b) : digit b q x = digit b q y ↔ q x = q y := by
  have h := digit_lt (q:=q) (x:=x) hy
  have g := digit_lt (q:=q) (x:=y) hx
  omega

noncomputable def label (b : Nat) (q : Nat → Nat) (d : Nat) : Nat := by
  classical
  exact if h : ∃ x < b, digit b q x = d then q h.choose else 0

theorem label_read (hx : x < b) : label b q (digit b q x) = q x := by
  have h : ∃ y < b, digit b q y = digit b q x := ⟨x,hx,rfl⟩
  rw [label,dif_pos h]
  exact (digit_eq h.choose_spec.1 hx).mp h.choose_spec.2

namespace Arena
variable {k c : Nat} {A : Nat → Code} (a : Arena k c A) {r i j t : Nat}

noncomputable def reply (r : Nat) : Tree :=
  fun j => digit ((A r).last+1) (a.tree r (a.tick j))

theorem positive (hx : x ≤ (A r).last) :
    0 < a.reply r j x ↔ 0 < a.tree r (a.tick j) x := digit_pos (Nat.lt_succ_of_le hx)

theorem less (hy : y ≤ (A r).last) :
    a.reply r j x < a.reply r j y ↔ a.tree r (a.tick j) x < a.tree r (a.tick j) y :=
  digit_lt (Nat.lt_succ_of_le hy)

theorem equal (hx : x ≤ (A r).last) (hy : y ≤ (A r).last) :
    a.reply r j x = a.reply r j y ↔ a.tree r (a.tick j) x = a.tree r (a.tick j) y :=
  digit_eq (Nat.lt_succ_of_le hx) (Nat.lt_succ_of_le hy)

theorem timed (hr : r < c) (hx : x ≤ (A r).last) (h : 0 < a.reply r j x) :
    j < a.calendar.length :=
  a.tick_inside ((a.refine _ hr).finite _ x hx ((a.positive hx).mp h)).1

theorem visible (hr : r < c) (hx : x ≤ (A r).last) (hy : y ≤ (A r).last)
    (p : a.tree r t x ≠ a.tree r t y) :
    ∃ j < a.calendar.length, a.tick j = t := by
  by_cases u : 0 < a.tree r t x
  · exact a.recorded hr hx u
  · exact a.recorded hr hy (show 0 < a.tree r t y by omega)

theorem earlier (hj : j < a.calendar.length) (hx : x ≤ (A r).last) (hy : y ≤ (A r).last)
    (h : SamePast (a.tree r) (a.tick j) x y) : SamePast (a.reply r) j x y := by
  intro i hi
  exact (a.equal hx hy).mpr (h _ (a.inc hi hj))

theorem restore (hr : r < c)
    (hx : x ≤ (A r).last) (hy : y ≤ (A r).last) (h : SamePast (a.reply r) j x y) :
    SamePast (a.tree r) (a.tick j) x y := by
  intro t ht
  apply Classical.byContradiction
  intro p
  obtain ⟨i,hi,rfl⟩ := a.visible hr hx hy p
  have lt : i < j := by
    rcases Nat.lt_trichotomy i j with v|v|v
    · exact v
    · subst i; omega
    · have := a.inc v hi
      omega
  exact p ((a.equal hx hy).mp (h i lt))

end Arena

end EH26.Geo.Words.Game
