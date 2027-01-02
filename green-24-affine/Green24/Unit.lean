module

public import Green24.Screen

@[expose] public section

namespace Green24.Unit

/-- In cyclic order a is the majority part of the row with the unique
minority point. The next two majority rows have sizes x and y. -/
def charge (pair : Bool) (c a x y u M : Nat) :=
  let m := c+1
  let B := H c+2+a
  if pair then 8*(M+H (m-u))+4*B+y ≤ 4*(m*m)+x+3
  else M+H (m-u)+B+H m ≤ m*m

def band (pair : Bool) (c x y u D : Nat) :=
  if pair then 7*u+9*y+15*(x-u)+9*(u-x)+24*D ≤ 4*c+16
  else 2*u+3*y+3*(x-u)+3*D ≤ c+3

theorem floor_band {c a x y u M D : Nat} {pair : Bool}
    (sum : a+x+y=c) (width : u ≤ c)
    (deficit : M+D=min x u+allowance c u)
    (bad : ¬charge pair c a x y u M) :
    band pair c x y u D := by
  have h := hmono (show c-u ≤ c by omega)
  have := remSq (c+1)
  have := remSq (c-u)
  have := remSq (c+1-u)
  have := remSq c
  have e : (c+1)*(c+1)=c*c+2*c+1 := by grind
  have f : (c+1-u)*(c+1-u)=(c-u)*(c-u)+2*(c-u)+1 := by
    rw [show c+1-u=c-u+1 by omega]; grind
  unfold charge at bad
  dsimp only at bad
  unfold allowance at deficit
  cases pair <;> simp only [band,if_true,if_false,Bool.false_eq_true] at * <;>
    unfold H at * <;> omega

theorem shape {c x y u D : Nat} {pair : Bool}
    (big : 14 ≤ c) (pos : 0 < u) (slope : 2*(c+1) ≤ 3*(x+min x y+y)+u)
    (test : band pair c x y u D) :
    2 ≤ max x u ∧ max x u ≤ 3*u := by
  cases pair <;> simp only [band,if_true,if_false,Bool.false_eq_true] at * <;> omega

theorem mix_deficit {u x y c M i J O D : Nat}
    (bound : M ≤ O+allowance c u) (ma : M ≤ O+i+J+y*u)
    (eq : M+D=min x u+allowance c u)
    (mix : 4*max x u*O+8*i ≤ 4*max x u*min x u+(x+u)*(x+u))
    (wide : 2 ≤ max x u) :
    8*allowance c u ≤ 4*max x u*D + (x+u)*(x+u)+8*(J+y*u) := by
  have h := Nat.mul_le_mul_left (4*max x u-8) bound
  generalize max x u = z at *
  generalize min x u = v at *
  generalize allowance c u = A at *
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le wide
  rw [show 4*(2+k)-8 = 4*k by omega] at h
  have hc := congrArg (fun n => 4*k*n) eq
  rw [show 4*(2+k)=8+4*k by omega] at mix ⊢
  simp only [Nat.add_mul, Nat.mul_add] at h hc mix ⊢
  omega

def line (pair : Bool) (c x y u D : Nat) :=
  800*c+450*(u-x) ≤ (if pair then 1355*u+1553*(x-u)+1748*y
    else 1005*u+970*(x-u)+2331*y) + 1800*D+700

private theorem poly {c u y z e f D J A : Int} (pair : Bool)
    (hu : 1 ≤ u) (hy : 0 ≤ y) (he : 0 ≤ e) (_hf : 0 ≤ f) (hd : 0 ≤ D)
    (zu : z=u+e) (ze : z ≤ 3*u)
    (sq : 8*A ≤ 4*z*D+4*u*u+6*u*e-3*u*f+8*(J+y*u))
    (low : 2*c*u-u*u ≤ 3*A+1)
    (beta : let n : Int := if pair then 47 else 97
            4*10609*J ≤ 4*(103*n*u*y+(103*z-n*u)*((103-n)*u))+10609) :
    800*c+450*f ≤ (if pair then 1355*u+1553*e+1748*y else 1005*u+970*e+2331*y) +
      1800*D+700 := by
  apply Int.le_of_mul_le_mul_left _ (show 0 < u by omega)
  have a := Int.mul_le_mul_of_nonneg_right ze hd
  have := Int.mul_nonneg (show 0 ≤ u by omega) hy
  have := Int.mul_nonneg (show 0 ≤ u by omega) he
  have := Int.mul_nonneg (show 0 ≤ u by omega) (show 0 ≤ u by omega)
  subst z
  cases pair <;> simp only [if_true,Bool.false_eq_true,if_false] at * <;> grind

private theorem sq_diff {x u : Int} (hx : 0 ≤ x) (_hu : 0 ≤ u) (le : x ≤ 3*u) :
    (x+u)*(x+u) ≤ 4*u*u+6*u*max (x-u) 0-3*u*max (u-x) 0 := by
  rcases Int.le_total x u with h|h
  · rw [show max (x-u) 0=0 by omega,show max (u-x) 0=u-x by omega]
    have := Int.mul_nonneg hx (show 0 ≤ u-x by omega)
    grind
  rw [show max (x-u) 0=x-u by omega,show max (u-x) 0=0 by omega]
  have := Int.mul_nonneg (show 0 ≤ x-u by omega) (show 0 ≤ 3*u-x by omega)
  grind

theorem straight {x u c y J D : Nat} (pair : Bool) (pos : 0 < u) (width : u ≤ c)
    (cap : J ≤ kernel x y u) (le : max x u ≤ 3*u)
    (sq : 8*allowance c u ≤ 4*max x u*D + (x+u)*(x+u)+8*(J+y*u)) :
    line pair c x y u D := by
  have b := beta_cap (Nat.le_max_left x u) (Nat.le_max_right x u) cap
    (if pair then 47 else 97) (by split <;> decide) (by split <;> decide)
  have e : (↑(x-u):Int)=max ((x:Int)-u) 0 := by omega
  have f : (↑(u-x):Int)=max ((u:Int)-x) 0 := by omega
  have s := sq_diff (x:=x) (u:=u) (by omega) (by omega) (by omega)
  rw [← e,← f] at s
  have t := Int.ofNat_le.mpr sq
  simp only [Int.natCast_add,Int.natCast_mul,Int.cast_ofNat_Int] at t
  have low : 2*(c:Int)*u-(u:Int)*u ≤ 3*(allowance c u:Int)+1 := by
    have q : c*c+u*u = (c-u)*(c-u)+2*c*u := by
      have h : c=c-u+u := by omega
      grind
    have := remSq c
    unfold allowance H at *
    rw [Nat.mul_assoc] at q
    rw [Int.mul_assoc]
    omega
  have result := poly (c:=c) (u:=u) (y:=y) (z:=↑(max x u)) (e:=↑(x-u)) (f:=↑(u-x))
    (D:=D) (J:=J) (A:=allowance c u) pair (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) low b
  unfold line
  cases pair <;> simp only [if_true,if_false,Bool.false_eq_true] at result ⊢ <;> omega

end Green24.Unit
