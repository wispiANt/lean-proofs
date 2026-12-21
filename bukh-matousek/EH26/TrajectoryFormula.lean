module

public import EH26.TrajectoryBackward

@[expose] public section

/-! Turn a finite list of scalar tests at each color word into one
formula testing all subwords, with coordinates pulled back to that word. -/
noncomputable section
namespace EH26.Trajectory
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni

variable {A F X : Type} [Lean.Grind.Field F] [LT F]

structure Checklist (T : EndTest A) where
  checks : List A → List Sentence
  covers : ∀ w p, p ∈ checks w ↔ T w p

namespace Checklist

def choices : List X → List (List X)
  | [] => [[]]
  | x::xs => choices xs ++ (choices xs).map (List.cons x)

theorem chosen {xs ys : List X} : ys ∈ choices xs ↔ ys.Sublist xs := by
  induction xs generalizing ys with
  | nil => simp [choices]
  | cons x xs ih =>
    rw [choices,List.mem_append,List.mem_map,List.sublist_cons_iff,ih]
    simp only [ih,and_comm,eq_comm]

def project {n : Nat} (is : List (Fin n)) : Env Term := fun d i j =>
  match is[i]? with
  | none => .int 0
  | some x => .var d x.val j

theorem project_ok (v : List (Tape F)) {n : Nat} (h : n = v.length) (is : List (Fin n)) :
    Subst.Realizes (project is) (read v)
      (read (is.map (fun i => v[i.val]'(h ▸ i.isLt)))) := by
  intro d i j
  simp only [project,read,List.getElem?_map]
  cases k : is[i]? with
  | none => exact Subst.zero
  | some x =>
    have m : x.val < v.length := h ▸ x.isLt
    simp [Term.eval,read,List.getElem?_eq_getElem m]

variable {T : EndTest A} (c : Checklist T)

def rule : Rule A := fun w =>
  .all (choices (List.finRange w.length)) fun is =>
    .all (c.checks (is.map w.get)) fun p => Subst.apply (project is) p

theorem rule_iff (xs : List (LogEntry A F)) :
    (c.rule (xs.map Prod.fst)).holds (ops F) (read (xs.map Prod.snd)) ↔ Accept T xs := by
  let f := fun i : Fin (xs.map Prod.fst).length =>
    xs[i.val]'(by simpa using i.isLt)
  have e : (List.finRange (xs.map Prod.fst).length).map f = xs := by
    apply List.ext_getElem <;> simp [f]
  have label : (xs.map Prod.fst).get = Prod.fst ∘ f := by
    funext i
    simp [f]
  have eval (is : List (Fin (xs.map Prod.fst).length)) (p : Sentence) :
      (Subst.apply (project is) p).holds (ops F) (read (xs.map Prod.snd)) ↔
      p.holds (ops F) (read ((is.map f).map Prod.snd)) := by
    rw [Subst.holds (project_ok _ (by simp) is),List.map_map]
    simp [f,Function.comp_def]
  simp only [rule,Sentence.all_iff,chosen,c.covers,eval,label,← List.map_map]
  constructor
  · intro h ys sub p m
    rw [← e] at sub
    obtain ⟨is,k,rfl⟩ := List.sublist_map_iff.mp sub
    exact h is k p m
  · intro h is k p m
    exact h _ (by have u := k.map f; rw [e] at u; exact u) p m

theorem interpret_eq (is : List Nat) :
    interpret (F:=F) c.rule is = terminal T is := by
  funext r v
  have e := c.rule_iff (is.map (logged r v))
  rw [List.map_map,List.map_map] at e
  exact propext e

theorem witness {s : Schedule A} {r : Index → A} {v : Index → Tape F}
    (h : Profile s T r v) (k : Index.painted r) : Witness s c.rule r v := by
  refine ⟨k,h.typed,h.coherent,?_⟩
  intro xs inc
  have e := c.rule_iff (xs.map (logged r v))
  rw [List.map_map,List.map_map] at e
  apply e.mpr
  intro ys sub p m
  obtain ⟨zs,t,rfl⟩ := List.sublist_map_iff.mp sub
  rw [List.map_map] at m ⊢
  exact h.tests zs (List.Pairwise.sublist t inc) p m

end Checklist
end EH26.Trajectory
