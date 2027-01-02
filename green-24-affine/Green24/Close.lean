module

public import Green24.Exception
public import Green24.Residual

@[expose] public section

namespace Green24.Run

theorem close {h : Profile} {u v : Cell} (lo : 15 ≤ h.sum.mass)
    (dp : 2 ≤ h.sum.d) (ord : h.sum.d ≤ h.sum.c) (ok : Verified h.sum.d h.sum.c)
    (a : ReducedWindow h h.sum.mass 1 u) (b : ReducedWindow h h.sum.mass 2 v)
    (pos : 0 < u.c+v.c) : Within h h.sum.mass u v := by
  apply Classical.byContradiction
  intro bad
  have dl : h.directLimit ≤ K h.sum.mass := by unfold Profile.directLimit; omega
  have pl : h.paidCap ≤ h.branchLimit := by
    have := opposite_le h
    unfold Profile.paidCap Profile.dCost Profile.branchLimit
    omega
  have good (e : Int) (he : e=1 ∨ e=2) (w z : Cell)
      (win : ReducedWindow h h.sum.mass e w)
      (width : 2*z.c+h.sum.d ≤ 2*h.sum.c)
      (up : 0 < w.c) (p : Bool) (aux : p=false → ¬ Direct h e w)
      (no : ¬ Joint h e w z) : Fee h h.sum.mass e w.c (h.mainPaid e w) p := by
    apply Classical.byContradiction
    intro fail
    have i := reduced_interesting rfl lo ord win up
    obtain ⟨A,X,Y,r,t⟩ := identify he (by omega) i ok (p:=p) fail aux
    exact no (handle r win.1 width t)
  have nu : ¬ Joint h 1 u v := by
    simp only [Joint,Int.reduceSub]
    unfold Within at bad
    omega
  have nv : ¬ Joint h 2 v u := by
    simp only [Joint,Int.reduceSub]
    unfold Within at bad
    omega
  have gu := good 1 (.inl rfl) u v a b.2.2.1
  have gv := good 2 (.inr rfl) v u b a.2.2.1
  have z (e : Int) (w : Cell) (eq : w.c=0) : h.mainCap e w=0 ∧ h.mainPaid e w=0 := by
    have := (main_cap h e w).1
    rw [eq,Nat.mul_zero] at this
    unfold Profile.mainPaid
    omega
  unfold Within at bad
  rcases Nat.eq_zero_or_pos u.c with zu|pu
  · have := z 1 u zu
    rw [zu,Nat.sub_zero] at bad
    have f := gv (by omega) false (by unfold Direct; omega) nv
    simp only [Fee,Bool.false_eq_true,if_false] at f
    omega
  rcases Nat.eq_zero_or_pos v.c with zv|pv
  · have := z 2 v zv
    rw [zv,Nat.sub_zero] at bad
    have f := gu pu false (by unfold Direct; omega) nu
    simp only [Fee,Bool.false_eq_true,if_false] at f
    omega
  have l := gu pu true (by simp) nu
  have r := gv pv true (by simp) nv
  simp only [Fee,if_true,Int.reduceSub] at l r
  omega

def Coverage := ∀ c d : Nat, 15 ≤ c+d → 2 ≤ d → d ≤ 21 → 3*d ≤ 2*c →
  ¬ Large c d → Verified d c

theorem pending (checks : Coverage) (m : Nat) (lo : 15 ≤ m) (_hi : m ≤ 242) :
    Pending m := by
  intro h mass dp small ratio reg _ u v a b fail
  subst m
  have ok := checks h.sum.c h.sum.d lo dp small ratio reg
  apply close lo dp (by omega) ok a b
  rcases fail with f|f <;> have := f.1.1 <;> omega

end Green24.Run
