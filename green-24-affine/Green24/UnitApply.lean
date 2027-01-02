module

public import Green24.UnitGrid
public import Green24.UnitBatch

@[expose] public section

namespace Green24.Unit

structure Offer (c x y i j u l M : Nat) : Prop where
  ix : i ≤ x
  lu : l ≤ u
  reach : Reach c x y u i j l M
  either : (u=0 ∧ M=0) ∨ Feasible c x y u M

theorem two_offers {c x y i j u v l k M N : Nat}
    (big : 14 ≤ c) (sum : x+y ≤ c) (p : 0 < u+v)
    (a : Offer c x y i j u l M) (b : Offer c y x j i v k N) :
    H c+2+(c-x-y)+M+N+H (c+1-u)+H (c+1-v) ≤ (c+1)*(c+1) := by
  have checks : Grids := grids
  have swap : c-y-x=c-x-y := by omega
  rcases a.either with ⟨rfl,rfl⟩|af
  · have bf := b.either.resolve_left (by omega)
    have ok : charge false c (c-y-x) y x v N := by
      apply Classical.byContradiction
      intro bad
      have := (surcharge checks big (by omega) bf bad).1
      contradiction
    simp only [charge,if_false,Bool.false_eq_true] at ok
    rw [Nat.sub_zero]
    omega
  rcases b.either with ⟨rfl,rfl⟩|bf
  · have ok : charge false c (c-x-y) x y u M := by
      apply Classical.byContradiction
      intro bad
      have := (surcharge checks big sum af bad).1
      contradiction
    simp only [charge,if_false,Bool.false_eq_true] at ok
    rw [Nat.sub_zero]
    omega
  by_cases h : charge true c (c-x-y) x y u M
  · by_cases g : charge true c (c-y-x) y x v N
    · simp only [charge,if_true] at h g
      omega
    have ok := (surcharge checks big (by omega) bf g).2
    have := reject_pair (every_ok ok af.2.1) b.reach af a.reach b.ix a.ix b.lu a.lu
    omega
  have ok := (surcharge checks big sum af h).2
  have := reject_pair (every_ok ok bf.2.1) a.reach bf b.reach a.ix b.ix a.lu b.lu
  omega

private theorem left_cap (i j w : Cell) : primary i j w ≤ kernel i.c j.mass w.c := by
  unfold primary; rw [smaller_eq]; exact Nat.min_le_left _ _

private theorem outer_zero (i j w : Cell) (z : j.d=0) : outerSlot i j w=0 := by
  have := outer_slot_cap i j w
  rw [z,kernel_zero_right] at this
  omega

private theorem reach_of {A X Y w : Cell} {c M : Nat} (sum : A.c+X.c+Y.c=c)
    (a : A.d=1) (x : X.d=0) (y : Y.d=0)
    (main : M ≤ primary X A w+primary Y X w+primary A Y w)
    (paid : M ≤ outerSlot X A w+allowance c w.c) :
    Reach c X.c Y.c w.c X.x Y.x w.x M := by
  have o := (slot_product X A w).2
  rw [a,Nat.one_mul] at o
  have h : outerSlot X A w ≤ opp X.c X.x w.c w.x := by
    simpa only [opp,smaller_eq,Cell.c,Nat.add_sub_cancel_left] using o
  refine ⟨by omega,?_⟩
  have e := main_le_slots X A w
  have f := main_le_slots Y X w
  rw [outer_zero _ _ _ x] at f
  have q := left_cap X A w
  have r := left_cap Y X w
  have s := left_cap A Y w
  rw [Cell.mass,a] at q
  rw [Cell.mass,x,Nat.add_zero] at r
  rw [Cell.mass,y,Nat.add_zero] at s
  unfold refined
  simp only [show c-X.c-Y.c=A.c by omega,smaller_eq,show X.c-X.x=X.y by simp [Cell.c],
    show Y.c-Y.x=Y.y by simp [Cell.c],show w.c-w.x=w.y by simp [Cell.c]]
  unfold innerSlot at e f
  omega

theorem offer {A X Y w : Cell} {c M : Nat} (sum : A.c+X.c+Y.c=c)
    (a : A.d=1) (x : X.d=0) (y : Y.d=0)
    (main : M ≤ primary X A w+primary Y X w+primary A Y w)
    (paid : M ≤ outerSlot X A w+allowance c w.c)
    (le : w.c ≤ c) (sl : w.c=0 ∨ 2*(c+1) ≤ 3*(X.c+min X.c Y.c+Y.c)+w.c) :
    Offer c X.c Y.c X.x Y.x w.c w.x M := by
  refine ⟨Nat.le_add_right _ _,Nat.le_add_right _ _,reach_of sum a x y main paid,?_⟩
  have q := left_cap X A w
  have r := left_cap Y X w
  have s := left_cap A Y w
  rw [Cell.mass,a] at q
  rw [Cell.mass,x,Nat.add_zero] at r
  rw [Cell.mass,y,Nat.add_zero] at s
  have m : M ≤ cap c X.c Y.c w.c := by
    unfold cap; rw [show c-X.c-Y.c=A.c by omega]; omega
  rcases Nat.eq_zero_or_pos w.c with z|p
  · have zero (i j : Nat) : kernel i j w.c=0 := by
      have := kernel_slope i j w.c
      rw [z,Nat.mul_zero] at this
      rw [z]
      omega
    unfold cap at m
    simp only [zero] at m
    exact .inl ⟨z,by omega⟩
  have o := outer_slot_cap X A w
  rw [a,kernel_swap] at o
  have t := kernel_slope X.c w.c 1
  rw [Nat.mul_one] at t
  have e : M ≤ gross c X.c w.c := by unfold gross; omega
  refine .inr ⟨p,le,sl.resolve_left (by omega),m,e,?_⟩
  intro wide
  have mix := slot_mix X A w
  dsimp only at mix
  rw [a,Nat.mul_one,Nat.one_mul] at mix
  have i := main_le_slots X A w
  have j := main_le_slots Y X w
  rw [outer_zero _ _ _ x] at j
  have k := inner_slot_cap Y X w
  have z := Nat.le_trans (kernel_slope A.c Y.c w.c)
    (Nat.mul_le_mul_right w.c (Nat.min_le_right _ _))
  apply mix_deficit paid _ _ mix wide
  · omega
  · unfold gross at *
    omega

def Rows (h : Profile) (e : Int) (A X Y : Cell) : Prop :=
  ∀ f, h.cycle e f = f X A + f Y X + f A Y

theorem aligned {h : Profile} {e : Int} {A X Y w : Cell} {m : Nat}
    (mass : h.sum.mass=m) (small : h.sum.d=1) (sum : A.c+X.c+Y.c=h.sum.c)
    (a : A.d=1) (x : X.d=0) (y : Y.d=0) (row : Rows h e A X Y)
    (r : ReducedWindow h m e w) :
    Offer h.sum.c X.c Y.c X.x Y.x w.c w.x (h.mainPaid e w) := by
  obtain ⟨_,_,le,g⟩ := r
  have d : m=h.sum.c+1 := by rw [← mass,Cell.mass,small]
  apply offer sum a x y
  · unfold Profile.mainPaid Profile.mainCap
    rw [row]
    exact Nat.min_le_left _ _
  · unfold Profile.mainPaid Profile.cross
    rw [row]
    simp only [outer_eq,outer_zero _ _ _ x,outer_zero _ _ _ y,Nat.add_zero]
    exact Nat.min_le_right _ _
  · omega
  · rcases g with z|⟨sl,_⟩
    · exact .inl z
    rw [row] at sl
    simp only [Cell.mass,x,y] at sl
    omega

theorem unit_case {h : Profile} {u v : Cell} {m : Nat}
    (big : 15 ≤ m) (mass : h.sum.mass=m) (small : h.sum.d=1)
    (a : ReducedWindow h m 1 u) (b : ReducedWindow h m 2 v)
    (p : 0 < u.c+v.c) : Within h m u v := by
  have order : m=h.sum.c+1 := by rw [← mass,Cell.mass,small]
  have c14 : 14 ≤ h.sum.c := by omega
  have s : h.a.c+h.b.c+h.c.c=h.sum.c := by simp only [Profile.sum,Cell.c]; omega
  have t : h.a.d+h.b.d+h.c.d=1 := small
  have bound : h.paidCap ≤ H h.sum.c+2+h.dot := by
    have := opposite_le h
    unfold Profile.paidCap Profile.dCost
    rw [small,show K 1=1 by rfl,K,if_neg (by omega),show 1*1/2=0 by rfl]
    omega
  right
  have goal (A X Y : Cell) (sum : A.c+X.c+Y.c=h.sum.c)
      (d : A.d=1) (x : X.d=0) (y : Y.d=0) (dot : h.dot=A.c)
      (r : Rows h 1 A X Y) (r' : Rows h 2 A Y X) :
      h.paidCap+h.mainPaid 1 u+h.mainPaid 2 v+(H (m-u.c)+H (m-v.c)) ≤ m*m := by
    have f := aligned mass small sum d x y r a
    have g := aligned mass small (show A.c+Y.c+X.c=h.sum.c by omega) d y x r' b
    have := two_offers c14 (by omega) p f g
    rw [order]
    omega
  rcases (show (h.a.d=1 ∧ h.b.d=0 ∧ h.c.d=0) ∨ (h.b.d=1 ∧ h.c.d=0 ∧ h.a.d=0) ∨
    (h.c.d=1 ∧ h.a.d=0 ∧ h.b.d=0) by omega) with ⟨da,db,dc⟩|⟨db,dc,da⟩|⟨dc,da,db⟩
  · apply goal h.a h.b h.c s da db dc
    · simp [Profile.dot,da,db,dc]
    all_goals intro f; simp [Profile.cycle] <;> omega
  · apply goal h.b h.c h.a (by omega) db dc da
    · simp [Profile.dot,da,db,dc]
    all_goals intro f; simp [Profile.cycle] <;> omega
  · apply goal h.c h.a h.b (by omega) dc da db
    · simp [Profile.dot,da,db,dc]
    all_goals intro f; simp [Profile.cycle] <;> omega

end Green24.Unit
