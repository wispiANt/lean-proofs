module

public import Green24.Prices

@[expose] public section

namespace Green24

def tariff (both : Bool) (c d A x y u : Int) :=
  if both then 394*c-300*d-600*A+150*(x-y)+800*u
  else 794*c-600*d-1200*A+800*u

def nonnegative (both : Bool) (c d u : Nat) (a x y : Cell) :=
  1200*(min x.c u:Int) ≤ tariff both c d a.c x.c y.c u

private theorem simple_slot {both : Bool} {c d u : Nat} {a x y : Cell}
    (ok : nonnegative both c d u a x y) :
    1200*slotPrice x.c a.c a.d u 0 ≤ 8192*((a.d:Int)*tariff both c d a.c x.c y.c u) := by
  have le : G4 x.c a.d u ≤ 4*(min x.c u*a.d) := by
    have := (kernel_floor x.c a.d u).1
    rw [kernel_swap] at this
    have := kernel_slope x.c u a.d
    omega
  have eq : (↑(min x.c u*a.d):Int) = (a.d:Int)*min (x.c:Int) u := by
    rw [Int.natCast_mul,Int.mul_comm,show min (x.c:Int) u=↑(min x.c u) by omega]
  have p := Int.mul_le_mul_of_nonneg_left ok (show 0 ≤ (a.d:Int) by omega)
  rw [Int.mul_left_comm (a.d:Int) 1200,← eq] at p
  unfold slotPrice
  omega

def margins (both : Bool) (c d u : Nat) (a x y : Cell) :=
  nonnegative both c d u a x y ∧ nonnegative both c d u x y a ∧ nonnegative both c d u y a x

private theorem simple_price {both : Bool} {c d u : Nat} {a x y : Cell}
    (sum : a.d+x.d+y.d=d) (ok : margins both c d u a x y) :
    1200*(slotPrice x.c a.c a.d u 0+slotPrice y.c x.c x.d u 0+slotPrice a.c y.c y.d u 0)
      +8192*floorCost c u ≤ 8192*(rawCharge (c+d) c d (a.c*a.d+x.c*x.d+y.c*y.d)
        (x.c*a.d+y.c*x.d+a.c*y.d) (y.c*a.d+a.c*x.d+x.c*y.d) u both - 1800) := by
  have p := simple_slot ok.1
  have q := simple_slot ok.2.1
  have r := simple_slot ok.2.2
  clear ok
  rw [← sum] at p q r ⊢
  cases both <;> simp only [rawCharge,floorCost,tariff,Int.natCast_add,Int.natCast_mul,
    if_true,if_false,Bool.false_eq_true] at * <;> grind

def Profile.marginsOK (h : Profile) (e : Int) (u : Nat) (both : Bool) :=
  if e=1 then margins both h.sum.c h.sum.d u h.a h.b h.c
  else margins both h.sum.c h.sum.d u h.a h.c h.b

theorem simple_priced (h : Profile) (e : Int) (u : Nat) (both : Bool) (he : e=1 ∨ e=2)
    (ok : h.marginsOK e u both) : Priced h e u both := by
  right
  refine ⟨0,by decide,by decide,?_⟩
  rcases he with rfl|rfl
  · have p := simple_price (a := h.a) (x := h.b) (y := h.c) (c := h.sum.c) (d := h.sum.d)
      (both := both) (u := u) rfl ok
    simp only [priceSum,Profile.shift,Profile.dot,Profile.cycle,Int.reduceSub,Int.reduceEq,
      if_true,if_false]
    exact p
  · have p := simple_price (a := h.a) (x := h.c) (y := h.b) (c := h.sum.c) (d := h.sum.d)
      (both := both) (u := u) (by simp [Profile.sum,Nat.add_right_comm]) ok
    simp only [priceSum,Profile.shift,Profile.dot,Profile.cycle,Int.reduceSub,Int.reduceEq,
      if_true,if_false]
    rw [Int.add_right_comm (slotPrice _ _ _ _ _) (slotPrice _ _ _ _ _) (slotPrice _ _ _ _ _),
      Nat.add_right_comm (h.a.c*h.a.d),Nat.add_right_comm (h.c.c*h.a.d),Nat.add_right_comm (h.b.c*h.a.d)]
    exact p

end Green24
