module

public import BM.Compact

@[expose] public section

/-! A finite avoiding tuple in the ultrapower satisfies the original
closed sentence for this length. Polynomial IVT transfers its truth
through the verified ordered-field decision procedure. -/
namespace BM
open EH26.Trajectory EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
variable {F : Type} {m k d : Nat}

theorem Poly.reindex (o : Ops F) (x : Matrix F m d) (f : Fin k → Fin m) (p : Poly k d) :
    (p.code ((List.finRange k).map f)).eval o (extend o x (empty o)) =
    (p.code (List.finRange k)).eval o (extend o (fun i => x (f i)) (empty o)) := by
  induction p with
  | coord i j => simp [code,Term.eval,extend,i.isLt,j.isLt,(f i).isLt]
  | _ => simp_all [code,Term.eval]

theorem Formula.reindex (o : Ops F) (x : Matrix F m d) (f : Fin k → Fin m) (p : Formula k d) :
    (p.code ((List.finRange k).map f)).holds o (extend o x (empty o)) ↔
    (p.code (List.finRange k)).holds o (extend o (fun i => x (f i)) (empty o)) := by
  induction p <;> simp_all [code,Sentence.holds,Poly.reindex]

theorem clause_reindex (o : Ops F) (x : Matrix F m d) (p : Predicate d) :
    (clause p m).holds o (extend o x (empty o)) ↔
    ∀ f : Fin p.arity → Fin m, ((List.finRange p.arity).map f).Sublist (List.finRange m) →
      ¬ (p.body.code (List.finRange p.arity)).holds o (extend o (fun i => x (f i)) (empty o)) := by
  simp only [clause,Sentence.all_iff,List.mem_filter,mem_tuples,beq_iff_eq,Sentence.holds]
  constructor
  · intro h f sub
    exact mt (Formula.reindex o x f p.body).mpr (h _ ⟨sub,by simp⟩)
  intro h rows good
  let f : Fin p.arity → Fin m := fun i => rows[i.val]'(by rw [good.2]; exact i.isLt)
  have eq : (List.finRange p.arity).map f = rows := by
    apply List.ext_getElem
    · simp [good.2]
    intro i _ _
    simp [f]
  rw [← eq]
  exact mt (Formula.reindex o x f p.body).mp (h f (eq.symm ▸ good.1))

theorem check_power_iff {a : Input} (U : Ultra Trials) (m : Nat) :
    a.check m = true ↔ ∃ x : Fin m → Vec (U.Power R) a.dim,
    ∀ p ∈ a.family, ∀ f : Fin p.arity → Fin m,
      ((List.finRange p.arity).map f).Sublist (List.finRange m) →
      ¬ (p.body.code (List.finRange p.arity)).holds (ops (U.Power R))
        (extend (ops (U.Power R)) (fun i => x (f i)) (empty (ops (U.Power R)))) := by
  rw [Input.check,P.check_correct (U.ivt R.ivt),Input.sentence,Sentence.holds]
  simp only [Sentence.all_iff,clause_reindex]

theorem transfer {a : Input} {U : Ultra Trials} {m : Nat}
    (x : Fin m → Vec (U.Power R) a.dim)
    (h : ∀ p ∈ a.family, ∀ f : Fin p.arity → Fin m,
      ((List.finRange p.arity).map f).Sublist (List.finRange m) →
      ¬ (p.body.code (List.finRange p.arity)).holds (ops (U.Power R))
        (extend (ops (U.Power R)) (fun i => x (f i)) (empty (ops (U.Power R))))) :
    a.check m = true :=
  (check_power_iff U m).mpr ⟨x,h⟩

end BM
