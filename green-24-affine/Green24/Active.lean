module

public import Green24.Scan
public import Green24.UnitApply

@[expose] public section

namespace Green24.Run

structure Aligned (h : Profile) (e : Int) (A X Y : Cell) : Prop where
  forward : Unit.Rows h e A X Y
  backward : Unit.Rows h (3-e) A Y X
  sc : A.c+X.c+Y.c=h.sum.c
  sd : A.d+X.d+Y.d=h.sum.d
  dot : h.dot=A.c*A.d+X.c*X.d+Y.c*Y.d
  cs : h.cSquares=A.c*A.c+X.c*X.c+Y.c*Y.c
  ds : h.dSquares=A.d*A.d+X.d*X.d+Y.d*Y.d

variable {h : Profile} {e : Int} {A X Y w : Cell} {p : Bool}

theorem align (h : Profile) (he : e=1 ∨ e=2) : ∃ A X Y, Aligned h e A X Y := by
  rcases he with rfl|rfl
  · refine ⟨h.a,h.b,h.c,?_,?_,?_,rfl,rfl,rfl,rfl⟩
    · intro f; simp [Profile.cycle]
    · intro f; simp [Profile.cycle]; omega
    simp only [Profile.sum,Cell.c]; omega
  refine ⟨h.a,h.c,h.b,?_,?_,?_,?_,?_,?_,?_⟩
  · intro f; simp [Profile.cycle]; omega
  · intro f; simp [Profile.cycle]
  · simp only [Profile.sum,Cell.c]; omega
  · simp only [Profile.sum]; omega
  · unfold Profile.dot; omega
  · unfold Profile.cSquares; omega
  unfold Profile.dSquares; omega

theorem Aligned.rot (r : Aligned h e A X Y) : Aligned h e X Y A := by
  obtain ⟨l,r,s,t,d,cs,ds⟩ := r
  constructor
  · intro f; rw [l]; omega
  · intro f; rw [r]; omega
  all_goals omega

def Failed (h : Profile) (e : Int) (w : Cell) (p : Bool) :=
  ¬ Fee h h.sum.mass e w.c (h.mainPaid e w) p

theorem charge (r : Aligned h e A X Y) (fail : Failed h e w p) :
    bill p h.sum.c h.sum.d ≤ base p h.sum.c h.sum.d w.c +
      rent p X.c Y.c A.c A.d X.d Y.d + 8*h.mainPaid e w := by
  have cd : h.sum.c*h.sum.d=(A.c+X.c+Y.c)*(A.d+X.d+Y.d) := by rw [r.sc,r.sd]
  unfold Failed Fee Profile.branchLimit Profile.shift Cell.mass at fail
  rw [r.forward,r.backward,r.dot] at fail
  cases p <;> simp only [bill,base,rent,coeff,if_true,Bool.false_eq_true,if_false] at *
  all_goals grind

def deficit (h : Profile) (e : Int) (w : Cell) :=
  allowance h.sum.c w.c - (h.cycle e fun i j => innerSlot i j w)

def Active (b d B T q o : Nat) := 0 < b ∧ b*B ≤ b*(T+d*q)+8*d*o

private theorem pick {b f g d B T q s t i j k : Nat} (dp : 0 < d) (sum : b+f+g=d)
    (bi : b=0 → i=0) (fj : f=0 → j=0) (gk : g=0 → k=0)
    (bound : B ≤ T+(q*b+s*f+t*g)+8*(i+j+k)) :
    Active b d B T q i ∨ Active f d B T s j ∨ Active g d B T t k := by
  have aux (n r v : Nat) (z : n=0 → v=0) (h : ¬ Active n d B T r v) :
      n*(T+d*r)+8*d*v ≤ n*B ∧ (n=0 ∨ n*(T+d*r)+8*d*v < n*B) := by
    rcases Nat.eq_zero_or_pos n with e|e
    · simp [z e,e]
    have := Nat.lt_of_not_ge (fun t => h ⟨e,t⟩)
    exact ⟨Nat.le_of_lt this,.inr this⟩
  apply Classical.byContradiction
  intro bad
  have a := aux b q i bi (fun z => bad (.inl z))
  have x := aux f s j fj (fun z => bad (.inr (.inl z)))
  have y := aux g t k gk (fun z => bad (.inr (.inr z)))
  have mul := Nat.mul_le_mul_left d bound
  have l : d*B=b*B+f*B+g*B := by rw [← sum,Nat.add_mul,Nat.add_mul]
  have m : d*T=b*T+f*T+g*T := by rw [← sum,Nat.add_mul,Nat.add_mul]
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_left_comm,Nat.mul_comm] at a x y mul l m
  omega

def Chosen (h : Profile) (e : Int) (w A X Y : Cell) (p : Bool) :=
  Active A.d h.sum.d (bill p h.sum.c h.sum.d+8*deficit h e w)
    (base p h.sum.c h.sum.d w.c+8*allowance h.sum.c w.c)
    (coeff p A.c Y.c) (outerSlot X A w)

theorem choose (he : e=1 ∨ e=2) (dp : 0 < h.sum.d) (fail : Failed h e w p) :
    ∃ A X Y, Aligned h e A X Y ∧ Chosen h e w A X Y p := by
  obtain ⟨A,X,Y,r⟩ := align h he
  have zero (i j : Cell) (hj : j.d=0) : outerSlot i j w=0 := by
    have := outer_slot_cap i j w
    rw [hj,kernel_zero_right] at this
    omega
  have b := charge r fail
  unfold rent Profile.mainPaid Profile.cross Profile.mainCap at b
  rw [r.forward,r.forward] at b
  simp only [outer_eq] at b
  have a := main_le_slots X A w
  have x := main_le_slots Y X w
  have y := main_le_slots A Y w
  have bound : bill p h.sum.c h.sum.d+8*deficit h e w ≤
      base p h.sum.c h.sum.d w.c+8*allowance h.sum.c w.c+
      (coeff p A.c Y.c*A.d+coeff p X.c A.c*X.d+coeff p Y.c X.c*Y.d)+
      8*(outerSlot X A w+outerSlot Y X w+outerSlot A Y w) := by
    unfold deficit; rw [r.forward]; omega
  rcases pick dp r.sd (zero X A) (zero Y X) (zero A Y) bound with t|t|t
  · exact ⟨A,X,Y,r,t⟩
  · exact ⟨X,Y,A,r.rot,t⟩
  exact ⟨Y,A,X,r.rot.rot,t⟩

end Green24.Run
