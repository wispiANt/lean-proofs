module

public import Green24.Support

@[expose] public section

namespace Green24

private theorem scale103 (a b w : Int) :
    Column.G (103*a) (103*b) (103*w) = 10609*Column.G a b w := by
  unfold Column.G
  grind

/-- Price βu/103 for the adjacent row. -/
theorem beta_cap {x y u z J : Nat} (xz : x ≤ z) (uz : u ≤ z)
    (cap : J ≤ kernel x y u) (β : Int) (hp : 0 ≤ β) (hb : β ≤ 103) :
    4*10609*(J:Int) ≤ 4*(103*β*u*y+(103*(z:Int)-β*u)*((103-β)*u))+10609 := by
  have a := Column.G_mono (p := 103*(18*x)) (P := 103*(18*z))
    (q := 103*(18*y)) (w := 103*(18*u)) (by omega) (by omega) (by omega) (by omega)
  have b := Column.support (t := 18*(β*u)) (p := 103*(18*z)) (q := 103*(18*u)) (w := 103*(18*y))
    (by have := Int.mul_nonneg hp (show 0 ≤ (u:Int) by omega); omega)
    (by have := Int.mul_le_mul_of_nonneg_right hb (show 0 ≤ (u:Int) by omega); omega)
    (by have := Int.mul_le_mul_of_nonneg_right hb (show 0 ≤ (u:Int) by omega); omega)
    (by omega)
  rw [scale103,Column.scaledG,Column.swap (by omega) (by omega) (by omega)] at a
  have eq : 18*(β*(u:Int))*(103*(18*y))+(103*(18*z)-18*(β*u))*(103*(18*u)-18*(β*u)) =
      324*(103*β*u*y+(103*(z:Int)-β*u)*((103-β)*u)) := by grind
  rw [eq] at b
  have := kernel_floor x y u
  omega

/-- Scaled form of the local charge, without subtracting min(x,u). -/
def unitRate (two : Bool) (c d A x y u : Int) :=
  if two then 397*c-300*d-600*A+150*(x-y)+800*u
  else 794*c-600*d-1200*A+800*u

private theorem geometry {A x y c d u : Int} (two : Bool)
    (_hx : 0 ≤ x) (_hy : 0 ≤ y) (hu : 0 < u)
    (sum : A+x+y=c) (size : 100*d ≤ c)
    (slope : 3*min x y + u + c + d ≥ 3*A)
    (neg : unitRate two c d A x y u < 1200*min x u) :
    let z := max x u
    z ≤ 2*u ∧ 2*d ≤ z ∧
    (if two then 750*z+450*y-206*c-400*u else 1200*z+1200*y-412*c-400*u) ≤
      unitRate two c d A x y u - 1200*min x u := by
  unfold unitRate at *
  cases two <;> simp only [Bool.false_eq_true,if_false,if_true] at * <;> omega

private theorem local_quad {z y c u J : Int} (two : Bool)
    (hu : 0 < u) (uz : u ≤ z) (zu : z ≤ 2*u)
    (neg : (if two then 750*z+450*y-206*c-400*u else 1200*z+1200*y-412*c-400*u) ≤ 0)
    (beta : let β : Int := if two then 47 else 97
            4*10609*J ≤ 4*(103*β*u*y+(103*z-β*u)*((103-β)*u))+10609) :
    z*(if two then 750*z+450*y-206*c-400*u else 1200*z+1200*y-412*c-400*u)
      + 800*(2*c*u-u*u) + 600 ≥ 300*(z+u)*(z+u)+2400*(J+y*u) := by
  have a := Int.mul_nonneg (show 0 ≤ z-u by omega) (show 0 ≤ 2*u-z by omega)
  have b := Int.mul_nonneg (show 0 ≤ z-u by omega) (show 0 ≤ u by omega)
  have p := Column.sq u
  cases two <;> simp only [Bool.false_eq_true,if_false,if_true] at *
  · have := Int.mul_nonneg (show 0 ≤ 1600*u-412*z by omega)
      (show 0 ≤ 412*c+400*u-1200*z-1200*y by omega)
    grind
  · have := Int.mul_nonneg (show 0 ≤ 1600*u-206*z by omega)
      (show 0 ≤ 206*c+400*u-750*z-450*y by omega)
    grind

def reserve (c u I : Int) := max 0 (400*(2*c*u-u*u)+600-1200*I)

private theorem local_bound {A x y c d u z b I i J O : Int} (two : Bool)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 < u) (hb : 0 ≤ b) (hd : 0 < d)
    (sum : A+x+y=c) (size : 100*d ≤ c) (ez : z=max x u)
    (slope : 3*min x y + u + c + d ≥ 3*A)
    (out : O ≤ b*min x u)
    (mix : 4*z*O+8*b*i ≤ b*(4*z*min x u+(x+u)*(x+u)))
    (inside : I ≤ i+J+y*u)
    (beta : let β : Int := if two then 47 else 97
            4*10609*J ≤ 4*(103*β*u*y+(103*z-β*u)*((103-β)*u))+10609) :
    d*(1200*O - b*unitRate two c d A x y u) ≤ b*reserve c u I := by
  have nn : 0 ≤ reserve c u I := by unfold reserve; omega
  have res := Int.mul_nonneg hb nn
  by_cases neg : unitRate two c d A x y u < 1200*min x u
  · obtain ⟨zu,dz,r⟩ := geometry two hx hy hu sum size slope neg
    rw [← ez] at zu dz r
    let T := if two then 750*z+450*y-206*c-400*u else 1200*z+1200*y-412*c-400*u
    have poly := local_quad (y := y) (c := c) two hu (show u ≤ z by omega) zu
      (show T ≤ 0 by unfold T; omega) beta
    have z0 : 0 < z := by omega
    have square := Int.mul_nonneg (show 0 ≤ z-x by omega) (show 0 ≤ z+x+2*u by omega)
    have slack := Int.mul_le_mul_of_nonneg_left r (show 0 ≤ z by omega)
    have cost : 300*(x+u)*(x+u)-2400*i ≤
        z*(unitRate two c d A x y u - 1200*min x u) + 2*reserve c u I := by
      have ready : 400*(2*c*u-u*u)+600-1200*I ≤ reserve c u I := by unfold reserve; omega
      grind
    have claim : z*(1200*O-b*unitRate two c d A x y u) ≤ 2*(b*reserve c u I) := by
      have := Int.mul_le_mul_of_nonneg_left cost hb
      grind
    apply Int.le_of_mul_le_mul_left _ z0
    have := Int.mul_le_mul_of_nonneg_left claim (show 0 ≤ d by omega)
    have := Int.mul_le_mul_of_nonneg_right dz res
    grind
  · have := Int.mul_le_mul_of_nonneg_left (show 1200*min x u ≤ unitRate two c d A x y u by omega) hb
    have t : 1200*O-b*unitRate two c d A x y u ≤ 0 := by grind
    have := Int.mul_le_mul_of_nonneg_left t (show 0 ≤ d by omega)
    omega

def innerSum (h : Profile) (e : Int) (w : Cell) := h.cycle e fun i j => innerSlot i j w
def outerSum (h : Profile) (e : Int) (w : Cell) := h.cycle e fun i j => outerSlot i j w

private theorem slot_bound (A x y w : Cell) (two : Bool) (d : Nat)
    (hd : 0 < d) (hu : 0 < w.c) (size : 100*d ≤ A.c+x.c+y.c)
    (slope : 3*min x.c y.c + w.c + (A.c+x.c+y.c) + d ≥ 3*A.c) :
    let I := innerSlot x A w + innerSlot y x w + innerSlot A y w
    let c : Int := A.c+x.c+y.c
    (d:Int)*(1200*(outerSlot x A w:Int) - (A.d:Int)*unitRate two c d A.c x.c y.c w.c) ≤
      (A.d:Int)*reserve c w.c I := by
  have a := slot_mix x A w
  have q := outer_slot_cap x A w
  have r := kernel_slope x.c w.c A.d
  rw [kernel_swap x.c A.d] at q
  have s := inner_slot_cap A y w
  have t := kernel_slope A.c y.c w.c
  have b := Nat.mul_le_mul_right w.c (Nat.min_le_right A.c y.c)
  have ub : innerSlot y x w ≤ kernel x.c y.c w.c := by
    have c := inner_slot_cap y x w
    have e : kernel y.c x.c w.c = kernel x.c y.c w.c := by
      unfold kernel
      rw [show depth y.c x.c w.c = depth x.c y.c w.c by unfold depth smaller; omega]
      grind
    exact Nat.le_trans c (Nat.le_of_eq e)
  have beta := beta_cap (Nat.le_max_left x.c w.c) (Nat.le_max_right x.c w.c) ub
    (if two then 47 else 97) (by split <;> decide) (by split <;> decide)
  dsimp only
  apply local_bound (z := ↑(max x.c w.c)) (i := innerSlot x A w) (J := innerSlot y x w)
    two (by omega) (by omega) (by omega) (by omega) (by omega) rfl (by omega) (by omega)
  · omega
  · rw [show min (x.c:Int) w.c = ↑(min x.c w.c) by omega,Int.mul_comm]
    exact_mod_cast Nat.le_trans q r
  · rw [show min (x.c:Int) w.c = ↑(min x.c w.c) by omega]
    dsimp only at a
    exact_mod_cast a
  · omega
  · exact beta

def rateSum (two : Bool) (c d l f g u : Int) :=
  if two then (397*c-300*d+800*u)*d-600*l+150*(f-g)
  else (794*c-600*d+800*u)*d-1200*l

private theorem three_slots (a x y w : Cell) (two : Bool) (c d : Nat)
    (hc : c=a.c+x.c+y.c) (hd : d=a.d+x.d+y.d)
    (dp : 0 < d) (up : 0 < w.c) (size : 100*d ≤ c)
    (sl : 3*(min x.c a.mass + min y.c x.mass + min a.c y.mass)+w.c ≥ 2*(c+d)) :
    1200*((outerSlot x a w:Int)+outerSlot y x w+outerSlot a y w) ≤
      rateSum two c d (↑(a.c*a.d+x.c*x.d+y.c*y.d)) (↑(x.c*a.d+y.c*x.d+a.c*y.d))
        (↑(y.c*a.d+a.c*x.d+x.c*y.d)) w.c +
      reserve c w.c (↑(innerSlot x a w+innerSlot y x w+innerSlot a y w)) := by
  unfold Cell.mass at sl
  have p := slot_bound a x y w two d dp up (by omega) (by omega)
  have q := slot_bound x y a w two d dp up (by omega) (by omega)
  have r := slot_bound y a x w two d dp up (by omega) (by omega)
  dsimp only at p q r
  rw [show (x.c:Int)+y.c+a.c=c by omega,
    show innerSlot y x w+innerSlot a y w+innerSlot x a w=innerSlot x a w+innerSlot y x w+innerSlot a y w by omega] at q
  rw [show (y.c:Int)+a.c+x.c=c by omega,
    show innerSlot a y w+innerSlot x a w+innerSlot y x w=innerSlot x a w+innerSlot y x w+innerSlot a y w by omega] at r
  rw [show (a.c:Int)+x.c+y.c=c by omega] at p
  have de : (d:Int)=a.d+(x.d:Int)+y.d := by omega
  apply Int.le_of_mul_le_mul_left _ (show 0 < (d:Int) by omega)
  clear sl hc hd size dp up
  rw [de] at p q r ⊢
  cases two <;> simp only [unitRate,rateSum,Bool.false_eq_true,if_false,if_true,
    Int.natCast_add,Int.natCast_mul] at * <;> grind

private theorem charge_of_rate {m c d l f g u M O I : Nat} (two : Bool)
    (mass : m=c+d) (size : 100*d ≤ c) (uc : u ≤ c) (bound : M ≤ I+O)
    (cap : 1200*(O:Int) ≤ rateSum two c d l f g u + reserve c u I) :
    Charge m c d l f g u M (over c u (M-O)) two := by
  have e : (↑((c-u)*(c-u)):Int) = (c:Int)*c-(2*c*u-(u:Int)*u) := by
    simp only [Int.natCast_mul,Int.ofNat_sub uc]; grind
  have h : 1200*(M:Int) ≤ rateSum two c d l f g u + 400*(2*(c:Int)*u-(u:Int)*u)+600+
      400*(over c u (M-O):Int) := by
    unfold over reserve at *

    have ce : (↑(c*c):Int) = (c:Int)*c := by simp
    rw [← ce] at e
    omega
  clear cap e
  unfold Charge saving rounding
  simp only [if_neg (show ¬ c < 100*d by omega)]
  have sub : u ≤ m := by omega
  cases two <;> simp only [Bool.false_eq_true,if_true,if_false,rateSum] at h ⊢
  all_goals
    apply Int.ofNat_le.mp
    simp only [Int.natCast_add,Int.natCast_mul,Int.ofNat_sub sub]
    rw [mass,Int.natCast_add]
    grind

theorem minority_charge (h : Profile) (e : Int) (w : Cell) (he : e=1 ∨ e=2)
    (dp : 0 < h.sum.d) (size : 100*h.sum.d ≤ h.sum.c)
    (up : 0 < w.c) (uc : w.c ≤ h.sum.c)
    (sl : 3*(h.cycle e fun i j => min i.c j.mass) + w.c ≥ 2*h.sum.mass)
    (both : Bool) : Charge h.sum.mass h.sum.c h.sum.d h.dot (h.shift e) (h.shift (3-e))
      w.c (h.mainCap e w) (over h.sum.c w.c (h.mainCap e w - h.cross e w)) both := by
  apply charge_of_rate (I := innerSum h e w) both rfl size uc
  · simp only [Profile.mainCap,innerSum,Profile.cross,outer_eq,Profile.cycle]
    split
    · have := main_le_slots h.b h.a w
      have := main_le_slots h.c h.b w
      have := main_le_slots h.a h.c w
      omega
    · have := main_le_slots h.c h.a w
      have := main_le_slots h.a h.b w
      have := main_le_slots h.b h.c w
      omega
  have hc : h.sum.c=h.a.c+h.b.c+h.c.c := by simp only [Profile.sum,Cell.c]; omega
  rcases he with rfl | rfl
  · have p := three_slots h.a h.b h.c w both _ _ hc rfl dp up size sl
    simp only [Profile.cross,Profile.cycle,Profile.dot,Profile.shift,innerSum,
      outer_eq,Int.reduceSub,Int.reduceEq,if_true,if_false,Int.natCast_add] at p ⊢
    exact p
  · simp only [Profile.cycle,Int.reduceEq,if_false,Cell.mass] at sl
    have p := three_slots h.a h.c h.b w both h.sum.c h.sum.d (by omega)
      (by change h.a.d+h.b.d+h.c.d=_; omega) dp up size (by unfold Cell.mass; omega)
    simp only [Profile.cross,Profile.cycle,Profile.dot,Profile.shift,innerSum,
      outer_eq,Int.reduceSub,Int.reduceEq,if_true,if_false,Int.natCast_add] at p ⊢
    simpa only [Int.add_assoc,Int.add_left_comm,Int.add_comm] using p

end Green24
