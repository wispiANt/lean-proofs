module

public import EH26.ProductPacking

/-! Every run used in the geometric counting theorem occurs among the
enumerated signed sublists of the appropriate optimization type. -/

@[expose] public section
namespace EH26.Geo.Words
open Erdos838.Core EH25.Opt Erdos838.Geometry

def dir (b : Bool) : Dir := if b then .cup else .cap
def flag : Dir → Bool
  | .cup => true
  | .cap => false

theorem flag_dir (b : Bool) : flag (dir b) = b := by cases b <;> rfl

private theorem extend (a : Code) (s : Bool) {x y z : Nat} (l : List Nat)
    (h : a.turns s (l++[x,y]) = true) (t : a.sign x y z = s) :
    a.turns s (l++[x,y,z]) = true ∧
    a.charges (l++[x,y,z]) = a.charges (l++[x,y]) ++ [a.edge y z] := by
  induction l with
  | nil => simp [Code.turns,Code.charges,t]
  | cons w ws ih =>
    cases ws with
    | nil => simp [Code.turns,Code.charges,t] at h ⊢; exact h
    | cons b bs =>
      cases bs with
      | nil => simp [Code.turns,Code.charges,t] at h ⊢; exact h
      | cons c cs =>
        simp only [List.cons_append,Code.turns,Bool.and_eq_true] at h ⊢
        obtain ⟨u,v⟩ := ih (by simpa only [List.cons_append,Code.turns,Bool.and_eq_true] using h.2)
        exact ⟨⟨h.1,by simpa only [List.cons_append,Code.turns,Bool.and_eq_true] using u⟩,by
          simpa only [List.cons_append,Code.charges,List.cons.injEq,true_and] using v⟩

variable {n : Nat} {v : Product n} {a : Code} {r x y k : Nat} {d : Dir}
    {charge : Nat → Nat → Nat → Nat} {W : Nat → Rat}

theorem run_rep (sz : v.size r = a.last+1)
    (sgn : ∀ x y z, v.sign r x y z = dir (a.sign x y z))
    (acts : ∀ x y, (charge r x y:Rat) = W (a.edge x y))
    (run : v.Run charge d r x y k) :
    y ≤ a.last ∧ ∃ l : List Nat, (l++[x,y]).Sublist (List.range (y+1)) ∧
      a.turns (flag d) (l++[x,y]) = true ∧ total (a.charges (l++[x,y])) W = k := by
  induction run with
  | @start x y h hy =>
    refine ⟨by omega,[],?_,rfl,?_⟩
    · rw [List.range_succ]
      exact (List.singleton_sublist.mpr (List.mem_range.mpr h)).append (List.Sublist.refl [y])
    · simp [Code.charges,total,acts,Rat.add_zero]
  | @next x y z b prev lt hz turn ih =>
    obtain ⟨_,l,sub,e,t⟩ := ih
    have sign : a.sign x y z = flag d := by rw [← turn,sgn,flag_dir]
    obtain ⟨e',t'⟩ := extend a _ l e sign
    refine ⟨by omega,l++[x],?_,by simpa only [List.append_assoc,List.cons_append,List.nil_append]
      using e',?_⟩
    · rw [List.range_succ]
      have h := sub.trans (List.range_sublist.mpr lt)
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using
        h.append (List.Sublist.refl [z])
    · simp only [List.append_assoc,List.cons_append,List.nil_append,t',EH25.Geo.total_append,
        t,total,Rat.natCast_add,Rat.add_zero,acts]

theorem in_longest {l : List Nat} {ls : List (List Nat)} (w : Nat → Rat)
    (m : l ∈ ls) : total l w ≤ longest w ls := by
  induction ls with
  | nil => contradiction
  | cons x xs ih =>
    rw [longest]
    change _ ≤ if total x w ≤ longest w xs then _ else _
    rcases List.mem_cons.mp m with rfl|h
    · split <;> grind
    · specialize ih h
      split <;> grind

theorem run_le (sz : v.size r = a.last+1)
    (sgn : ∀ x y z, v.sign r x y z = dir (a.sign x y z))
    (acts : ∀ x y, (charge r x y:Rat) = W (a.edge x y))
    (run : v.Run charge d r x y k) :
    (k:Rat) ≤ longest W (a.runs (flag d)) := by
  obtain ⟨h,l,sub,e,t⟩ := run_rep sz sgn acts run
  rw [← t]
  exact in_longest W ((a.mem_runs _ _).mpr ⟨_,sub.trans (List.range_sublist.mpr (by omega)),e,rfl⟩)

def price (u : Family) (i : Nat → Nat) (b : Nat → Nat) (r x y : Nat) :=
  u.k + b ((u.entry (i r)).edge x y)

def load (u : Family) (i : Nat → Nat) (b : Nat → Nat) (d : Dir) (r : Nat) : Nat :=
  (longest (fun j => ((u.k + b j : Nat) : Rat)) ((u.entry (i r)).runs (flag d))).floor.toNat

theorem bounds (u : Family) (i : Nat → Nat) (b : Nat → Nat) (d : Dir)
    (sz : ∀ r, v.size r = (u.entry (i r)).last+1)
    (sgn : ∀ r x y z, v.sign r x y z = dir ((u.entry (i r)).sign x y z)) :
    v.Bounds (price u i b) d (load u i b d) := by
  intro r _ x y k run
  have h := run_le (W:=fun j => ((u.k + b j : Nat) : Rat)) (sz r) (sgn r)
    (fun _ _ => rfl) run
  rw [← Rat.intCast_natCast] at h
  have t := Rat.le_floor_iff.mpr h
  unfold load
  omega

end EH26.Geo.Words
