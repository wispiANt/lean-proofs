module

public import EH26.MarkerCommon
public import EH26.ProductCalendar

/-! Slot count for an individual retained copy, without sorting
the sample or assuming any other copies are present. The adjacent
boundary argument follows ProductCalendar. -/

@[expose] public section
namespace EH26.Geo.Words.Game.Marker
open EH25.Opt

private theorem adjacent (q : Nat → Nat) (x y : Nat) (lt : x < y) (ne : q x ≠ q y) :
    ∃ i, x ≤ i ∧ i < y ∧ q i ≠ q (i+1) := by
  induction y with
  | zero => omega
  | succ y ih =>
    by_cases e : q y = q (y+1)
    · rw [← e] at ne
      have xy : x ≠ y := fun eq => ne (congrArg q eq)
      obtain ⟨i,h,l,u⟩ := ih (by omega) ne
      exact ⟨i,h,by omega,u⟩
    · exact ⟨y,by omega,by omega,e⟩

variable {D : Type} {S : System D} {C : Calendar} {a : Copy} {k x y t : Nat}

private theorem opening (v : Refinement k C.stop C.level a.code a.tree) (xy : x < y) (hy : y ≤ a.code.last)
    (px : 0 < a.tree t x) (py : 0 < a.tree t y) (ne : a.tree t x ≠ a.tree t y) :
    ∃ i < a.code.last, splitAt a.tree i (i+1) = t := by
  obtain ⟨i,xl,iy,e⟩ := adjacent (a.tree t) x y xy ne
  have same := (v.active t x y (by omega) hy px).mp py
  have l := v.between xl (Nat.le_of_lt iy) hy t same
  have r := v.between (show x ≤ i+1 by omega) iy hy t same
  obtain ⟨d,past⟩ := first_answer (x:=i) (y:=i+1) (q:=a.tree) ⟨t,e⟩
  exact ⟨i,by omega,Nat.le_antisymm (Nat.le_of_not_gt fun lt => e (past t lt))
    (Nat.le_of_not_gt fun lt => d ((l _ lt).symm.trans (r _ lt)))⟩

noncomputable def Copy.slots (C : Calendar) (a : Copy) :=
  (List.range a.code.last).map fun i => C.slot (splitAt a.tree i (i+1))

theorem Copy.uses_mem (v : Refinement k C.stop C.level a.code a.tree) :
    ∀ s, a.Uses C s → s ∈ a.slots C := by
  rintro s ⟨x,hx,t,rfl,px⟩
  obtain ⟨y,hy,py,ne⟩ := v.splits t x hx px
  have w : ∃ i < a.code.last, splitAt a.tree i (i+1) = t := by
    rcases Nat.lt_trichotomy x y with lt|eq|gt
    · exact opening (C:=C) (a:=a) v lt hy px py ne
    · exact False.elim (ne (congrArg (a.tree t) eq))
    · exact opening (C:=C) (a:=a) v gt hx py px ne.symm
  obtain ⟨i,hi,e⟩ := w
  exact List.mem_map.mpr ⟨i,List.mem_range.mpr hi,congrArg C.slot e⟩

end EH26.Geo.Words.Game.Marker
