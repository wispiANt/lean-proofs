module

public import EH26.TrajectorySound

@[expose] public section

/-! Indiscernibility by color for complete histories, in physical order.
Exterior rows may be held fixed. Substitution also allows permutations,
repeated coordinates and polynomial observations. -/
noncomputable section
namespace EH26.Trajectory
open EH25.SweepOnline EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
open Std

variable {I A F B : Type} [Lean.Grind.Field F] [LT F]

def Same (e e' : Env F) := ∀ p : Sentence, p.holds (ops F) e ↔ p.holds (ops F) e'

theorem Same.substitute {e e' u u' : Env F} (h : Same e e') (f : Env Term)
    (a : Subst.Realizes f e u) (b : Subst.Realizes f e' u') : Same u u' :=
  fun p => (Subst.holds a p).symm.trans ((h _).trans (Subst.holds b p))

theorem Same.orient {xs ys : List (Tape F)}
    (h : Same (read xs) (read ys)) (e : xs.length = ys.length) (b : Bool) :
    Same (read (orient b xs)) (read (orient b ys)) :=
  h.substitute _ (Subst.orient_ok b xs) (by rw [e]; exact Subst.orient_ok b ys)

theorem Same.select {n : Nat} {xs ys : List (Tape F)}
    (h : Same (read xs) (read ys)) (u : n = xs.length) (w : n = ys.length)
    (is : List (Fin n)) :
    Same (read (is.map (fun i => xs[i.val]'(u ▸ i.isLt))))
      (read (is.map (fun i => ys[i.val]'(w ▸ i.isLt)))) :=
  h.substitute _ (Checklist.project_ok _ u is) (Checklist.project_ok _ w is)

theorem split_last (xs : List I) : xs = [] ∨ ∃ ps a, xs = ps ++ [a] := by
  have h := List.reverse_reverse xs
  cases e : xs.reverse with
  | nil => left; rw [e] at h; exact h.symm
  | cons x l => right; rw [e,List.reverse_cons] at h; exact ⟨l.reverse,x,h.symm⟩

variable [LT I] [LE I] [LawfulOrderLT I] [IsLinearOrder I]

theorem terminal_cut {s : Schedule A} {l : Round A B} {c : I → B} {v : I → Tape F}
    (h : ∀ xs : List I, Increasing xs → ∀ D, Coherent D (.play s l) (xs.map (logged c v)))
    {xs ys : List I} (x : Increasing (orient l.back xs)) (y : Increasing (orient l.back ys))
    (e : xs.map c = ys.map c) : Same (read (xs.map v)) (read (ys.map v)) := by
  rcases split_last xs with rfl|⟨ps,a,rfl⟩
  · have t : ys = [] := by simpa using e.symm
    subst ys; exact fun _ => Iff.rfl
  rcases split_last ys with rfl|⟨qs,b,rfl⟩
  · simp at e
  have q := congrArg List.reverse e
  simp at q
  intro p
  have t := projection h ps a [] qs b [] x y q.2 (congrArg l.prior q.1) rfl p
  simpa only [snapshot,List.map_append,List.map_nil,List.map_map,Function.comp_def,logged,
    List.map_singleton] using t

namespace Profile
variable {s : Schedule A} {T : EndTest A} {c : I → A} {v : I → Tape F}

theorem indiscernible (h : Profile s T c v) {xs ys : List I}
    (x : Increasing xs) (y : Increasing ys) (e : xs.map c = ys.map c) :
    Same (read (xs.map v)) (read (ys.map v)) := by
  cases s with
  | start =>
    rw [blank xs v h.typed,blank ys v h.typed]
    exact fun _ => Iff.rfl
  | play s l =>
    have k := terminal_cut h.coherent (xs:=orient l.back xs) (ys:=orient l.back ys)
      (by rw [orient_twice]; exact x) (by rw [orient_twice]; exact y)
      (by rw [orient_map,orient_map,e])
    have len := congrArg List.length e
    simp only [List.length_map] at len
    rw [orient_map,orient_map] at k
    have w := k.orient (by cases l.back <;> simp [EH25.SweepOnline.orient,len]) l.back
    rw [orient_twice,orient_twice] at w
    exact w

theorem exterior (h : Profile s T c v) (left right : List I) {xs ys : List I}
    (x : Increasing (left ++ xs ++ right)) (y : Increasing (left ++ ys ++ right))
    (e : xs.map c = ys.map c) :
    Same (read (left.map v ++ xs.map v ++ right.map v))
      (read (left.map v ++ ys.map v ++ right.map v)) := by
  simpa only [List.map_append] using h.indiscernible x y (by simp only [List.map_append,e])

omit [LE I] [LawfulOrderLT I] [IsLinearOrder I] in
theorem previous {l : Round A B} {T : EndTest B} {c : I → B}
    (h : Profile (.play s l) T c v) :
    Profile s (fun _ _ => False) (l.prior ∘ c) (tail ∘ v) := by
  refine ⟨fun i => (h.typed i).1,fun _ _ _ m => False.elim m,?_⟩
  intro xs u D
  obtain ⟨k,_⟩ := h.coherent xs u D
  rw [List.map_map] at k
  exact k

end Profile
end EH26.Trajectory
