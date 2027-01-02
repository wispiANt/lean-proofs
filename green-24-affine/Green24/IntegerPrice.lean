module

public import Green24.ShortWidth
public import Green24.Prices

@[expose] public section

namespace Green24

/-- Integer pricing for the finite recurrence. The two kernel bounds
are exact integers. Round the weighted bound down slot by slot. -/
def integerPrice (x y b u n : Nat) :=
  let o := kernel x b u
  let p := Column.weighted x (2*b) u n
  min (p.toNat / ((16-n)*16) + 16)
    (min (32*o+n*kernel x y u) ((32-n)*o+n*kernel x (y+b) u))

theorem integer_slot (i j w : Cell) {n : Nat} (hn : n < 16) :
    n*primary i j w + (32-n)*crossCap i j w ≤ integerPrice i.c j.c j.d w.c n := by
  have c := outer_eq i j w
  rw [c]
  have m := main_le_slots i j w
  have t := outer_slot_cap i j w
  have h := inner_slot_cap i j w
  have q := weighted_slot i j w n (by omega) (by omega)
  have r : primary i j w ≤ kernel i.c (j.c+j.d) w.c := by
    unfold primary; rw [smaller_eq]; exact Nat.min_le_left _ _
  have a : n*primary i j w+(32-n)*outerSlot i j w ≤
      32*outerSlot i j w+n*innerSlot i j w := by
    have := Nat.mul_le_mul_left n m
    rw [Nat.sub_mul,Nat.mul_add] at *
    have := Nat.mul_le_mul_right (outerSlot i j w) (show n ≤ 32 by omega)
    omega
  unfold integerPrice
  apply Nat.le_min.mpr
  constructor
  · apply Nat.le_trans a
    have l : 0 < (16-n)*16 := by omega
    have pp := Int.self_le_toNat (Column.weighted i.c (2*j.d) w.c n)
    have ub : ((16-n)*16)*(32*outerSlot i j w+n*innerSlot i j w) ≤
        (Column.weighted i.c (2*j.d) w.c n).toNat + ((16-n)*16)*16 := by
      apply Int.ofNat_le.mp
      simp only [Int.natCast_add,Int.natCast_mul,Int.ofNat_sub (show n ≤ 16 by omega),
        Int.cast_ofNat_Int]
      grind
    apply (Nat.sub_le_iff_le_add).mp
    exact (Nat.le_div_iff_mul_le l).mpr (by rw [Nat.mul_comm,Nat.mul_sub]; omega)
  exact Nat.le_min.mpr ⟨Nat.le_trans a (Nat.add_le_add (Nat.mul_le_mul_left _ t)
    (Nat.mul_le_mul_left _ h)), by
      rw [Nat.add_comm]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ t) (Nat.mul_le_mul_left _ r)⟩

def Profile.integerSum (h : Profile) (e : Int) (u n : Nat) :=
  h.cycle e fun i j => integerPrice i.c j.c j.d u n

theorem integer_sum (h : Profile) (e : Int) (w : Cell) {n : Nat} (hn : n < 16) :
    n*h.mainCap e w + (32-n)*h.cross e w ≤ h.integerSum e w.c n := by
  unfold Profile.mainCap Profile.cross Profile.integerSum Profile.cycle
  split
  · have := integer_slot h.b h.a w hn
    have := integer_slot h.c h.b w hn
    have := integer_slot h.a h.c w hn
    simp only [Nat.mul_add]; omega
  · have := integer_slot h.c h.a w hn
    have := integer_slot h.a h.b w hn
    have := integer_slot h.b h.c w hn
    simp only [Nat.mul_add]; omega

theorem integer_paid (h : Profile) (e : Int) (w : Cell) {n : Nat} (hn : n < 16) :
    h.mainPaid e w ≤ (h.integerSum e w.c n + (32-n)*allowance h.sum.c w.c)/32 := by
  have a : h.mainPaid e w ≤ h.mainCap e w := Nat.min_le_left _ _
  have b : h.mainPaid e w ≤ h.cross e w + allowance h.sum.c w.c := Nat.min_le_right _ _
  have t := Nat.mul_le_mul_left n a
  have s := Nat.mul_le_mul_left (32-n) b
  have q := integer_sum h e w hn
  rw [Nat.mul_add] at s
  have eq : (32-n)*h.mainPaid e w + n*h.mainPaid e w = 32*h.mainPaid e w := by
    rw [← Nat.add_mul,Nat.sub_add_cancel (by omega)]
  apply (Nat.le_div_iff_mul_le (by decide : 0<32)).mpr
  rw [Nat.mul_comm]
  omega

end Green24
