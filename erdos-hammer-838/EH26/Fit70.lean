module

public import EH26.Order69

/-! Pull back a homogeneous physical order to traversal coordinates.
Only common-label copies can collide. Break their ties by traversal
index to obtain a total order even before filtering inactive copies. -/

@[expose] public section
namespace EH26.Frame.Fit70
open Std Erdos838.Group Sweep Sweep.Flags Pass62 Describe60
open Order69 (Label)
variable {a n c r : Nat} {I D : Type}
variable (back : Bool) (o : Pivot.OrderTable (Label a)) (d : Directions I)

def physical (n : Nat) : Label a × Nat → Label a × Nat
  | (.inl j,_) => (.inl j,0)
  | (.inr j,i) => (.inr j,pos back n i + 1)

def physicalRel (x y : Label a) (t : Ordering) : Ordering :=
  match x,y with
  | .inl _,.inl _ => .eq
  | .inl _,.inr _ => .lt
  | .inr _,.inl _ => .gt
  | .inr _,.inr _ => if back then t.swap else t

def order : Pivot.OrderTable (Label a) := fun _ x y t =>
  let h := physicalRel back x y t
  o false x y h || (decide (x=y) && decide (h=.eq) && decide (t=.lt))

theorem fst (x : Label a × Nat) : (physical back n x).1 = x.1 := by
  obtain ⟨u,i⟩ := x
  cases u <;> rfl

theorem bound {x : Label a × Nat} (hx : x.2 < n) : (physical back n x).2 < n+1 := by
  obtain ⟨u,i⟩ := x
  cases u
  · exact Nat.zero_lt_succ _
  · exact Nat.succ_lt_succ (Chain68.pos_lt back hx)

theorem phys_rel {x y : Label a × Nat} (hx : x.2 < n) (hy : y.2 < n) :
    rel (physical back n x).2 (physical back n y).2 = physicalRel back x.1 y.1 (rel x.2 y.2) := by
  obtain ⟨u,i⟩ := x
  obtain ⟨v,j⟩ := y
  change i < n at hx
  change j < n at hy
  cases u <;> cases v <;> cases back <;>
    simp [physical,physicalRel,rel,pos] <;>
    (repeat' split) <;> first | rfl | omega

theorem beats {x y : Label a × Nat} (hx : x.2 < n) (hy : y.2 < n) (s : Bool) :
    (Pivot.reader d (order back o)).beats s x y = true ↔
      (Pivot.reader d o).beats false (physical back n x) (physical back n y) = true ∨
        physical back n x = physical back n y ∧ x.2 < y.2 := by
  have eq (i j : Nat) : rel i j = .eq ↔ i=j := by unfold rel; split <;> simp <;> omega
  have lt (i j : Nat) : rel i j = .lt ↔ i<j := by unfold rel; (repeat' split) <;> simp_all
  simp only [Reading.beats,Pivot.reader,order,← phys_rel back hx hy,Bool.or_eq_true,
    Bool.and_eq_true,decide_eq_true_eq,eq,lt,Prod.ext_iff,fst]

theorem checks (ok : OrderChecks (Pivot.reader d o) 3) (n : Nat) :
    OrderChecks (Pivot.reader d (order back o)) n := by
  have h := three_indices _ ok (n+1)
  constructor
  · intro s x hx
    rw [← Bool.not_eq_true,beats back o d hx hx,h.irr false _ (bound back hx)]
    simp
  · intro s x y hx hy
    rw [beats back o d hx hy,beats back o d hy hx]
    rcases h.total false _ _ (bound back hx) (bound back hy) with b|e|b
    · exact .inl (.inl b)
    · rcases Nat.lt_trichotomy x.2 y.2 with t|t|t
      · exact .inl (.inr ⟨e,t⟩)
      · exact .inr (.inl (Prod.ext (by simpa only [fst] using congrArg Prod.fst e) t))
      · exact .inr (.inr (.inr ⟨e.symm,t⟩))
    · exact .inr (.inr (.inl b))
  · intro s x y z hx hy hz
    rw [beats back o d hx hy,beats back o d hy hz,beats back o d hx hz]
    rintro (a|⟨e,i⟩) (b|⟨f,j⟩)
    · exact .inl (h.trans false _ _ _ (bound back hx) (bound back hy) (bound back hz) a b)
    · exact .inl (by rw [← f]; exact a)
    · exact .inl (by rw [e]; exact b)
    · exact .inr ⟨e.trans f,Nat.lt_trans i j⟩

end EH26.Frame.Fit70
