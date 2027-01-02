module

public import Green24.Identify

@[expose] public section

namespace Green24.Run

/-- In the size-17 exceptions only the first width needs the split
into residue classes modulo four. -/
def splitRow (x b i : Nat) : Cell := ⟨i,x-i,b⟩

def splitValue (A X Y w : Cell) :=
  min (primary X A w+primary Y X w+primary A Y w)
    (outerSlot X A w+outerSlot Y X w+outerSlot A Y w+allowance 15 w.c) + H (17-w.c)

def splitCheck (a x y b f g u limit : Nat) :=
  every u fun l => every a fun i => every x fun j => every y fun k =>
    decide (splitValue (splitRow a b i) (splitRow x f j)
      (splitRow y g k) (splitRow u 0 l) ≤ limit)

set_option maxHeartbeats 10000000 in
theorem split_one : splitCheck 7 4 4 2 0 0 2 97=true := by decide +kernel
set_option maxHeartbeats 10000000 in
theorem split_two : splitCheck 5 5 5 1 0 1 5 99=true := by decide +kernel
set_option maxHeartbeats 10000000 in
theorem split_three : splitCheck 5 5 5 1 1 0 5 99=true := by decide +kernel

variable {h : Profile} {e : Int} {A X Y w v : Cell}

theorem split_ok {limit : Nat} (r : Unit.Rows h e A X Y) (c : h.sum.c=15)
    (wd : w.d=0) (t : splitCheck A.c X.c Y.c A.d X.d Y.d w.c limit=true) :
    h.mainPaid e w+H (17-w.c) ≤ limit := by
  have small (a : Cell) : a.x ≤ a.c := Nat.le_add_right _ _
  have recov (a : Cell) : splitRow a.c a.d a.x=a := by
    simp [splitRow,Cell.c]
  have q := of_decide_eq_true
    (every_ok (every_ok (every_ok (every_ok t (small w)) (small A)) (small X)) (small Y))
  have eq : splitRow w.c 0 w.x=w := by rw [← wd]; exact recov _
  rw [recov,recov,recov,eq] at q
  unfold Profile.mainPaid Profile.mainCap Profile.cross
  rw [r,r,c]
  simp only [outer_eq]
  exact q

def Joint (h : Profile) (e : Int) (w v : Cell) :=
  h.sameCap + h.mainCap e w + h.mainCap (3-e) v +
      (H (h.sum.mass-w.c)+H (h.sum.mass-v.c)) ≤ h.sum.mass*h.sum.mass ∨
  h.paidCap + h.mainPaid e w + h.mainPaid (3-e) v +
      (H (h.sum.mass-w.c)+H (h.sum.mass-v.c)) ≤ h.sum.mass*h.sum.mass

theorem balanced (r : Aligned h e A X Y) (c : h.sum.c=9) (d : h.sum.d=6)
    (a : A.c=3) (x : X.c=3) (y : Y.c=3) (b : A.d=2) (f : X.d=2) (g : Y.d=2)
    (u : w.c=3) (l : v.c ≤ 6) : Joint h e w v := by
  have cost : h.sameCap ≤ 75 := by
    have o := opposite_le h
    rw [r.dot,a,x,y,b,f,g] at o
    unfold Profile.sameCap Profile.dCost
    rw [r.cs,r.ds,a,x,y,b,f,g,c,d]
    have : min (K 9) (3*3+3*3+3*3) = 27 := by decide
    rw [this]
    omega
  have i := main_triples r.forward w
  have j := main_triples r.backward v
  rw [a,x,y,b,f,g,u] at i
  rw [a,x,y,b,f,g] at j
  have test : every 6 (fun z => decide (triples 3 3 3 2 2 2 z+H (15-z) ≤ 75))=true := by decide
  have j' := of_decide_eq_true (every_ok test l)
  have i' : triples 3 3 3 2 2 2 3+H (15-3) ≤ 75 := by decide
  left
  rw [Cell.mass,c,d,u]
  change h.sameCap+_+_+(H (15-3)+H (15-v.c)) ≤ 225
  omega


theorem seventeen {L M : Nat} (r : Aligned h e A X Y) (c : h.sum.c=15) (d : h.sum.d=2)
    (wd : w.d=0) (l : v.c ≤ 14)
    (t : splitCheck A.c X.c Y.c A.d X.d Y.d w.c L=true)
    (test : every 14 (fun z => decide
      (externalSum Y.c X.c A.c A.d Y.d X.d z+allowance 15 z+H (17-z) ≤ M))=true)
    (bound : 80+(A.c*A.d+X.c*X.d+Y.c*Y.d)+L+M ≤ 289) : Joint h e w v := by
  have cost : h.paidCap ≤ 80+(A.c*A.d+X.c*X.d+Y.c*Y.d) := by
    have o := opposite_le h
    rw [r.dot] at o
    unfold Profile.paidCap Profile.dCost
    rw [c,d,show K 15=76 by decide,show K 2=2 by decide]
    omega
  have i := split_ok r.forward c wd t
  have j := paid_triples r.backward v
  rw [c] at j
  have z := of_decide_eq_true (every_ok test l)
  right
  rw [Cell.mass,c,d]
  change h.paidCap+_+_+(H (17-w.c)+H (17-v.c)) ≤ 289
  omega

theorem handle (r : Aligned h e A X Y) (wd : w.d=0) (l : 2*v.c+h.sum.d ≤ 2*h.sum.c)
    {p : Bool} (ex : exception p h.sum.c h.sum.d X.c Y.c w.c A.d X.d=true) :
    Joint h e w v := by
  have sc := r.sc
  have sd := r.sd
  simp only [exception,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at ex
  rcases ex with ⟨⟨⟨⟨⟨⟨c,d⟩,x⟩,y⟩,u⟩,b⟩,f⟩|⟨⟨⟨_,c⟩,d⟩,z⟩
  · exact balanced r c d (by omega) x y b f (by omega) u (by omega)
  rcases z with ⟨⟨⟨x,y⟩,u⟩,b⟩|⟨⟨⟨x,y⟩,u⟩,b⟩
  · have a : A.c=7 := by omega
    have f : X.d=0 := by omega
    have g : Y.d=0 := by omega
    apply seventeen (L:=97) (M:=98) r c d wd (by omega)
    · rw [a,x,y,b,f,g,u]; exact split_one
    all_goals rw [a,x,y,b,f,g]; decide
  have a : A.c=5 := by omega
  rcases (show (X.d=0 ∧ Y.d=1) ∨ (X.d=1 ∧ Y.d=0) by omega) with ⟨f,g⟩|⟨f,g⟩
  · apply seventeen (L:=99) (M:=100) r c d wd (by omega)
    · rw [a,x,y,b,f,g,u]; exact split_two
    all_goals rw [a,x,y,b,f,g]; decide
  apply seventeen (L:=99) (M:=100) r c d wd (by omega)
  · rw [a,x,y,b,f,g,u]; exact split_three
  all_goals rw [a,x,y,b,f,g]; decide

end Green24.Run
