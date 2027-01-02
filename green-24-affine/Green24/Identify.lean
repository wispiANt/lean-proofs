module

public import Green24.Locate

@[expose] public section

namespace Green24.Run

variable {h : Profile} {e : Int} {A X Y w : Cell} {p : Bool}

theorem main_triples (r : Unit.Rows h e A X Y) (w : Cell) :
    h.mainCap e w ≤ triples X.c Y.c A.c A.d X.d Y.d w.c := by
  unfold Profile.mainCap
  rw [r]
  simp only [primary,smaller_eq,triples,Cell.mass]
  omega

theorem paid_triples (r : Unit.Rows h e A X Y) (w : Cell) :
    h.mainPaid e w ≤ externalSum X.c Y.c A.c A.d X.d Y.d w.c+allowance h.sum.c w.c := by
  have := paidBound_ok h e w
  unfold Profile.paidBound at this
  rw [r,r] at this
  exact Nat.le_trans this (Nat.min_le_right _ _)

def Direct (h : Profile) (e : Int) (w : Cell) :=
  K h.sum.mass + h.mainCap e w + H (h.sum.mass-w.c) + H h.sum.mass ≤ h.sum.mass*h.sum.mass

theorem identify (he : e=1 ∨ e=2) (dp : 0 < h.sum.d)
    (int : Interesting h h.sum.mass e w.c) (v : Verified h.sum.d h.sum.c)
    (fail : Failed h e w p) (extra : p=false → ¬ Direct h e w) :
    ∃ A X Y, Aligned h e A X Y ∧
      exception p h.sum.c h.sum.d X.c Y.c w.c A.d X.d=true := by
  obtain ⟨A,X,Y,r,ch⟩ := choose he dp fail
  obtain ⟨box,low⟩ := box_of r ch int
  have mul (n : Nat) (le : h.mainPaid e w ≤ n) :
      bill p h.sum.c h.sum.d ≤ base p h.sum.c h.sum.d w.c+
        rent p X.c Y.c A.c A.d X.d Y.d+8*n := by
    have := charge r fail
    omega
  have mt := main_triples r.forward w
  have cand : Candidate p h.sum.c h.sum.d w.c X.c Y.c A.c A.d X.d Y.d := by
    refine ⟨r.sc,r.sd,ch.1,?_,mul _ (Nat.le_trans (Nat.min_le_left ..) mt),
      mul _ (paid_triples r.forward w)⟩
    have z := int.2.2.2.2.2
    rw [r.forward] at z
    change h.sum.mass*h.sum.mass ≤ 3*triples X.c Y.c A.c A.d X.d Y.d w.c +
      (h.sum.mass-w.c)*(h.sum.mass-w.c) at z
    rw [← Cell.mass]
    unfold critical
    dsimp only
    split
    · omega
    rename_i hp
    have := extra (by cases p <;> simp_all only [not_true_eq_false] <;> rfl)
    unfold Direct at this
    omega
  refine ⟨A,X,Y,r,locate box cand low int.2.1 int.2.2.1 v ?_⟩
  intro n hn
  have lt : weights.all (fun n => decide (n<16))=true := by decide
  have b := of_decide_eq_true (List.all_eq_true.mp lt n hn)
  have q := integer_paid h e w b
  unfold Profile.integerSum at q
  rw [r.forward] at q
  exact mul _ q

end Green24.Run
