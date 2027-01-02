module

public import Green24.Active

@[expose] public section

namespace Green24.Run

private theorem blend {b d B T q o V R i j z v W Q L C : Nat}
    (sel : Active b d (B+8*R) T q o)
    (ov : o ≤ b*v)
    (mix : 4*z*o+8*b*i ≤ b*(4*z*v+Q))
    (credit : V ≤ R+i+j)
    (zw : z ≤ W) (dw : 2*d ≤ W)
    (eq : T+d*q+8*d*v+d*L=C) :
    B+d*L ≤ C ∧ 2*d*(8*V) ≤ W*(C-B-d*L)+2*d*(Q+8*j) := by
  obtain ⟨bp,s⟩ := sel
  have a := Nat.mul_le_mul_left (8*d) ov
  have eb := congrArg (b*·) eq
  have ok : B+d*L ≤ C := by
    apply Nat.le_of_mul_le_mul_left _ bp
    grind
  refine ⟨ok,?_⟩
  let G := C-B-d*L
  have gap : G+B+d*L=C := by unfold G; omega
  have gb := congrArg (b*·) gap
  have rem : 8*d*b*v+8*b*R ≤ b*G+8*d*o := by grind
  have pad := Nat.mul_le_mul_left (4*(W-z)) ov
  have pad' : W-z+z=W := by omega
  have m : 4*W*o+8*b*V ≤ b*(4*W*v+Q+8*j)+8*b*R := by
    have := Nat.mul_le_mul_left (8*b) credit
    have p1 := congrArg (fun a => 4*a*o) pad'
    have p2 := congrArg (fun a => b*(4*a*v)) pad'
    grind
  have r1 := Nat.mul_le_mul_left W rem
  have r2 := Nat.mul_le_mul_left (2*d) m
  have r3 := Nat.mul_le_mul_right (8*b*R) dw
  change _ ≤ W*G+_
  apply Nat.le_of_mul_le_mul_left _ bp
  grind

variable {h : Profile} {e : Int} {A X Y w : Cell} {p : Bool}

private theorem spread {a x y b f g c d u : Nat}
    (s : a+x+y=c) (t : b+f+g=d)
    (r : 3*(min x (a+b)+min y (x+f)+min a (y+g))+u ≥ 2*(c+d)) :
    Spread c d u x y a ∧ 2*d ≤ c+u := by
  have := Nat.min_le_left x (a+b)
  have := Nat.min_le_left y (x+f)
  have := Nat.min_le_left a (y+g)
  have := Nat.min_le_right x (a+b)
  have := Nat.min_le_right y (x+f)
  have := Nat.min_le_right a (y+g)
  exact ⟨⟨by omega,by omega,by omega,by omega,by omega,by omega⟩,by omega⟩

theorem box_of (r : Aligned h e A X Y) (ch : Chosen h e w A X Y p)
    (int : Interesting h h.sum.mass e w.c) :
    Box p h.sum.c h.sum.d w.c X.c Y.c A.c ∧ 2*h.sum.d ≤ h.sum.c+w.c := by
  have sl := int.2.2.2.2.1
  rw [r.forward] at sl
  obtain ⟨spr,low⟩ := spread r.sc r.sd sl
  have o := outer_slot_cap X A w
  rw [kernel_swap] at o
  have ov := Nat.le_trans o (kernel_slope X.c w.c A.d)
  rw [Nat.mul_comm] at ov
  have cr : allowance h.sum.c w.c ≤ deficit h e w+innerSlot X A w+
      (kernel X.c Y.c w.c+kernel A.c Y.c w.c) := by
    have ker : kernel Y.c X.c w.c ≤ kernel X.c Y.c w.c := by
      unfold kernel
      rw [show depth Y.c X.c w.c=depth X.c Y.c w.c by unfold depth smaller; omega]
      dsimp only
      rw [Nat.mul_comm (Y.c-depth X.c Y.c w.c)]
      exact Nat.le_refl _
    have := inner_slot_cap Y X w
    have := inner_slot_cap A Y w
    unfold deficit; rw [r.forward]; omega
  have eq : coeff p A.c Y.c+8*min X.c w.c+(loss p X.c w.c+beta p*Y.c)=
      alpha p*h.sum.c+(8-alpha p)*w.c := by
    have := r.sc
    cases p <;> simp only [coeff,alpha,beta,loss,if_true,if_false,Bool.false_eq_true] <;> omega
  have t := blend (L:=loss p X.c w.c+beta p*Y.c) (C:=total p h.sum.c h.sum.d w.c)
    ch ov (slot_mix X A w) cr (Nat.le_max_right (2*h.sum.d) _) (Nat.le_max_left _ _) (by
      unfold total; rw [← eq]; grind)
  have := r.sd
  have := ch.1
  refine ⟨⟨by omega,int.1,r.sc,spr,by have := t.1; omega,?_,?_⟩,low⟩
  · unfold spare; have := t.1; omega
  have m := t.2
  rw [Nat.mul_add h.sum.d (loss ..),← Nat.mul_assoc h.sum.d (beta p),← Nat.sub_sub] at m
  exact m

end Green24.Run
