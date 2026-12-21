module

public import BM.Statement
public import BM.Multilinear

@[expose] public section

/-! Select a single monomial vector for the entire family. Produce ordered
ring terms for expansion coefficients in an arbitrary rectangular matrix. -/
namespace BM.Lift
open EH26.Frame EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni Lean.Grind
variable {d k r : Nat} {F : Type} [Lean.Grind.Field F]

theorem coverage {ps : List (Predicate d)} {p : Predicate d} (hp : p ∈ ps)
    {q : Poly p.arity d} (hq : q ∈ atoms p.body) : needed q ⊆ basis ps :=
  fun _ h => List.mem_flatMap.mpr ⟨p,hp,List.mem_flatMap.mpr ⟨q,hq,h⟩⟩

variable [LT F]
theorem product_code {A : Type} (as : List A) (f : A → Term) (e : Env F) :
    (as.foldr (fun i t => Term.mul (f i) t) (Term.int 1)).eval (ops F) e =
      prod as (fun i => (f i).eval (ops F) e) := by
  induction as with
  | nil => exact Lean.Grind.Ring.intCast_one
  | cons a as ih =>
    rw [List.foldr_cons,Term.eval,ih]
    rfl

theorem symbol_eval (ws : List (Word d)) (p : Poly k d)
    (C : Fin r → Vec Term (ws.length+1)) (j : Fin k → Fin r) (e : Env F) :
    (symbol ws p C j).eval (ops F) e =
      coefficient (observe ws p) (dim:=fun _ => r) (fun _ i => Term.values (ops F) e (C i)) j := by
  unfold symbol coefficient observe
  induction expand p with
  | nil => exact Lean.Grind.Ring.intCast_zero
  | cons a as ih =>
    rw [List.foldr_cons,Term.eval,ih,Term.eval,
      product_code _ (fun i => C (j i) (slot (a.2 i) ws))]
    rfl

end BM.Lift
