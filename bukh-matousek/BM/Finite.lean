module

public import BM.Statement
public import BM.Input

@[expose] public section

namespace BM
open EH26.Sweep.Scalar Field.Uni
variable {d k m : Nat}

noncomputable def env (M : Matrix R m d) := extend (ops R) M (empty (ops R))

theorem Poly.correct (M : Matrix R m d) (rows : List (Fin m)) (p : Poly k d) :
    (p.code rows).eval (ops R) (env M) = p.eval (rows.map M) := by
  induction p with
  | coord i j =>
    simp only [code, eval, List.getElem?_map]
    cases rows[i.val]? with
    | none => rfl
    | some r => simp [Term.eval,env,extend,r.isLt,j.isLt]
  | _ => simp_all [code,eval,Term.eval]

theorem Formula.correct (M : Matrix R m d) (rows : List (Fin m)) (p : Formula k d) :
    (p.code rows).holds (ops R) (env M) ↔ p.eval (rows.map M) := by
  induction p <;> simp_all [code,eval,Sentence.holds,Poly.correct] <;> rfl

def tuples {X : Type} : List X → List (List X)
  | [] => [[]]
  | x::xs => let ts := tuples xs; ts ++ ts.map (x :: ·)

theorem mem_tuples {X : Type} (t xs : List X) :
    t ∈ tuples xs ↔ t.Sublist xs := by
  induction xs generalizing t with
  | nil => simp [tuples]
  | cons x xs ih =>
    simp only [tuples,List.mem_append,List.mem_map,List.sublist_cons_iff,ih]
    exact or_congr_right <| exists_congr fun r => by
      exact ⟨fun ⟨a,b⟩ => ⟨b.symm,a⟩,fun ⟨a,b⟩ => ⟨b,a.symm⟩⟩

def clause (p : Predicate d) (m : Nat) : Sentence :=
  Sentence.all ((tuples (List.finRange m)).filter (fun t => t.length == p.arity))
    fun t => .neg (p.body.code t)

theorem clause_iff (M : Matrix R m d) (p : Predicate d) :
    (clause p m).holds (ops R) (env M) ↔
    Everywhere Predicate.arity (fun i t => ¬ Predicate.holds i t) p ((List.finRange m).map M) := by
  simp only [clause,Sentence.all_iff,List.mem_filter,mem_tuples,beq_iff_eq,
    Sentence.holds,Formula.correct,Everywhere,Predicate.holds]
  constructor
  · intro h t sub len
    obtain ⟨rows,s,rfl⟩ := List.sublist_map_iff.mp sub
    exact h rows ⟨s,by simpa using len⟩
  · exact fun h t ht => h _ (ht.1.map M) (by simpa using ht.2)

def Input.sentence (a : Input) (m : Nat) :=
  Sentence.ex m a.dim (Sentence.all a.family fun p => clause p m)

def Input.check (a : Input) (m : Nat) := Field.check (a.sentence m)

theorem Input.correct (a : Input) (m : Nat) : a.check m = true ↔ a.feasible m := by
  rw [check,R.check_correct,sentence,Sentence.holds]
  change (∃ M : Matrix R m a.dim, (Sentence.all a.family _).holds (ops R) (env M)) ↔ _
  simp only [Sentence.all_iff,clause_iff]
  constructor
  · rintro ⟨M,h⟩
    exact ⟨_,by simp,h⟩
  · rintro ⟨xs,rfl,h⟩
    refine ⟨xs.get,?_⟩
    have e : (List.finRange xs.length).map xs.get = xs := by
      apply List.ext_getElem <;> simp
    rw [e]
    exact h

theorem Input.es_iff_rejection (a : Input) : a.isES ↔ ∃ m, a.check m = false := by
  simp only [isES,es_iff,← Bool.not_eq_true,correct,feasible]

end BM
