module

public import Green24.IntegerPrice

@[expose] public section

namespace Green24

/-- A width that might need a finite estimate in the majority column. -/
def Interesting (h : Profile) (m : Nat) (e : Int) (u : Nat) :=
  0 < u ∧ 2*u+h.sum.d ≤ 2*h.sum.c ∧
  (u+h.sum.d ≤ h.sum.c ∨ (h.sum.d ≤ 3 ∧ u+h.sum.d ≤ h.sum.c+1)) ∧
  3*h.sum.d ≤ 2*h.sum.c ∧
  3*(h.cycle e fun i j => min i.c j.mass)+u ≥ 2*m ∧
  m*m ≤ 3*(h.cycle e fun i j => kernel i.c j.mass u)+(m-u)*(m-u)

theorem reduced_interesting {h : Profile} {m : Nat} {e : Int} {w : Cell}
    (hm : h.sum.mass=m) (lo : 15 ≤ m) (ord : h.sum.d ≤ h.sum.c)
    (rw : ReducedWindow h m e w) (p : 0 < w.c) : Interesting h m e w.c := by
  subst m
  obtain ⟨_,_,le,hc⟩ := rw
  obtain ⟨sl,cap⟩ := hc.resolve_left (by omega)
  have main : h.mainCap e w ≤ h.cycle e fun i j => kernel i.c j.mass w.c := by
    unfold Profile.mainCap Profile.cycle
    split <;> simp only [primary,smaller_eq] <;> omega
  have sc : h.cycle e (fun i j => min i.c j.mass) ≤ h.sum.c := by
    have : h.sum.c=h.a.c+h.b.c+h.c.c := by simp only [Profile.sum,Cell.c]; omega
    unfold Profile.cycle
    split <;> dsimp only <;> omega
  have up := (main_cap h e w).2
  have col := one_column_profile h e w.c ord
  dsimp only at col
  have eq : h.sum.mass=h.sum.c+h.sum.d := rfl
  have aux {c d u : Nat} (a : 2*u+d ≤ 2*c)
      (b : 4*((c+d)*(c+d))+4*(c*d) ≤ 4*(c*c)+12*(d*u)+9+4*((c+d-u)*(c+d-u))) :
      u+d ≤ c ∨ (d ≤ 3 ∧ u+d ≤ c+1) := by
    have bound : 4*((c:Int)-u)*((u:Int)+d-c) ≤ 9 := by
      have t := Int.ofNat_le.mpr b
      simp only [Int.natCast_add,Int.natCast_mul,Int.ofNat_sub (show u ≤ c+d by omega)] at t
      grind
    by_cases g : u+d ≤ c
    · exact .inl g
    have aa := Int.mul_le_mul_of_nonneg_left (show (1:Int) ≤ (u:Int)+d-c by omega)
      (show 0 ≤ (c:Int)-u by omega)
    rw [Int.mul_assoc] at bound
    by_cases f : u+d ≤ c+1
    · rw [Int.mul_one] at aa
      omega
    have := Int.mul_le_mul_of_nonneg_left (show (2:Int) ≤ (u:Int)+d-c by omega)
      (show 0 ≤ (c:Int)-u by omega)
    omega
  have near := aux le (by rw [← eq]; omega)
  exact ⟨p,le,near,by omega,sl,by omega⟩

def Profile.priceBound (h : Profile) (e : Int) (u n : Nat) :=
  (h.integerSum e u n + (32-n)*allowance h.sum.c u)/32

def Profile.paidBound (h : Profile) (e : Int) (u : Nat) :=
  min (h.cycle e fun i j => kernel i.c j.mass u)
    ((h.cycle e fun i j => kernel i.c j.d u) + allowance h.sum.c u)

theorem paidBound_ok (h : Profile) (e : Int) (w : Cell) :
    h.mainPaid e w ≤ h.paidBound e w.c := by
  have a (i j : Cell) : crossCap i j w ≤ kernel i.c j.d w.c := by
    rw [outer_eq]
    exact outer_slot_cap _ _ _
  have b (i j : Cell) : primary i j w ≤ kernel i.c j.mass w.c := by
    unfold primary; rw [smaller_eq]; exact Nat.min_le_left _ _
  unfold Profile.mainPaid Profile.paidBound Profile.mainCap Profile.cross Profile.cycle
  split
  · have := a h.b h.a
    have := a h.c h.b
    have := a h.a h.c
    have := b h.b h.a
    have := b h.c h.b
    have := b h.a h.c
    dsimp only
    omega
  · have := a h.c h.a
    have := a h.a h.b
    have := a h.b h.c
    have := b h.c h.a
    have := b h.a h.b
    have := b h.b h.c
    dsimp only
    omega

def Fee (h : Profile) (m : Nat) (e : Int) (u x : Nat) (pair : Bool) : Prop :=
  if pair then
    8*(x+H (m-u)) + 4*h.branchLimit + h.shift (3-e) ≤
      4*(m*m) + h.shift e + 3
  else
    x+H (m-u)+h.branchLimit+H m ≤ m*m

def Screen (h : Profile) (m : Nat) (e : Int) (u : Nat) (pair : Bool) :=
  Fee h m e u (h.paidBound e u) pair ∨
  (¬pair ∧ K m + (h.cycle e fun i j => kernel i.c j.mass u) + H (m-u) + H m ≤ m*m) ∨
  ∃ n, n < 16 ∧ Fee h m e u (h.priceBound e u n) pair

theorem Screen.ok {h : Profile} {m : Nat} {e : Int} {w : Cell} {pair : Bool}
    (a : Screen h m e w.c pair) :
    Fee h m e w.c (h.mainPaid e w) pair ∨
    (¬pair ∧ K m + h.mainCap e w + H (m-w.c) + H m ≤ m*m) := by
  have mono (x : Nat) (p : h.mainPaid e w ≤ x) (b : Fee h m e w.c x pair) :
      Fee h m e w.c (h.mainPaid e w) pair := by
    cases pair <;> simp only [Fee,if_true,Bool.false_eq_true,if_false] at * <;> omega
  rcases a with a|⟨n,hk⟩|⟨n,hn,s⟩
  · exact .inl (mono _ (paidBound_ok _ _ _) a)
  · have main : h.mainCap e w ≤ h.cycle e fun i j => kernel i.c j.mass w.c := by
      unfold Profile.mainCap Profile.cycle
      split <;> simp only [primary,smaller_eq] <;> omega
    exact .inr ⟨n,by omega⟩
  · exact .inl (mono _ (integer_paid _ _ _ hn) s)

def Within (h : Profile) (m : Nat) (u v : Cell) :=
  min h.directLimit h.sameCap + h.mainCap 1 u + h.mainCap 2 v + (H (m-u.c)+H (m-v.c)) ≤ m*m ∨
  h.paidCap + h.mainPaid 1 u + h.mainPaid 2 v + (H (m-u.c)+H (m-v.c)) ≤ m*m

theorem screened_pair {h : Profile} {m : Nat} {u v : Cell} (hm : h.sum.mass=m)
    (p : 0 < u.c+v.c)
    (a : 0 < u.c → Screen h m 1 u.c (decide (0 < v.c)))
    (b : 0 < v.c → Screen h m 2 v.c (decide (0 < u.c))) : Within h m u v := by
  have dl : h.directLimit ≤ K m := by unfold Profile.directLimit; rw [hm]; omega
  have pl : h.paidCap ≤ h.branchLimit := by
    have := opposite_le h
    unfold Profile.paidCap Profile.dCost Profile.branchLimit
    omega
  have z (e : Int) (w : Cell) (eq : w.c=0) : h.mainCap e w=0 ∧ h.mainPaid e w=0 := by
    have := (main_cap h e w).1
    rw [eq,Nat.mul_zero] at this
    unfold Profile.mainPaid
    omega
  unfold Within
  rcases Nat.eq_zero_or_pos u.c with zu|pu
  · have := z 1 u zu
    have sb := b (by omega)
    rw [zu,show decide (0 < (0:Nat))=false by decide] at sb
    have := Screen.ok (w:=v) sb
    simp only [Fee,Bool.false_eq_true,if_false] at this
    rw [zu,Nat.sub_zero]
    omega
  rcases Nat.eq_zero_or_pos v.c with zv|pv
  · have := z 2 v zv
    have sa := a pu
    rw [zv,show decide (0 < (0:Nat))=false by decide] at sa
    have := Screen.ok (w:=u) sa
    simp only [Fee,Bool.false_eq_true,if_false] at this
    rw [zv,Nat.sub_zero]
    omega
  have sa := Screen.ok (w:=u) (a pu)
  have sb := Screen.ok (w:=v) (b pv)
  simp only [decide_eq_true pu,decide_eq_true pv,Fee,if_true,Int.reduceSub,not_true_eq_false,
    false_and,or_false] at sa sb
  omega

end Green24
