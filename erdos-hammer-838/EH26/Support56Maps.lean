module

public import EH26.Support56

/-! Agreement of the actual coordinates and of the q entries on arbitrary
packets satisfying the pair and local tests. A point need only belong
to a cell at one of the two sites. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Support56
open Std Trajectory Gap45 Min47 Cell48 Cells Place49 Sweep49 Natural
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
open Cert50 Linear Sweep51 Option50 Sweep50 Seed48 Initial54 Matrix54
open scoped Classical
attribute [local instance] Model.field Model.le Model.lt Model.law Model.linear Model.ordered
variable {K : Type} [Lean.Grind.Field K] [LT K]

theorem expr_eq {L : Type} [Lean.Grind.Field L] [LT L] (cs : List L) (e e' : Env K)
    (ys ts bs : List K) (sz : bs.length = cs.length)
    (x : Move49.Expr L) (ok : ∀ z ∈ x.coeffs, z ∈ cs) :
    (expr cs ts.length ys.length x).eval (ops K) (binders (binders (binders e ys) ts) bs) =
    (expr cs ts.length ys.length x).eval (ops K) (binders (binders (binders e' ys) ts) bs) := by
  induction x with
  | coeff c =>
    have h := List.idxOf_lt_length_of_mem (ok c (.head _))
    rw [expr,Term.eval,Term.eval,coord _ _ _ (by omega),coord _ _ _ (by omega)]
  | coord i =>
    rw [expr]
    split
    · rename_i m
      have read_at (r : Env K) :
          (Term.var (cs.length + (ts.length+i)) 0 0).eval (ops K)
            (binders (binders (binders r ys) ts) bs) = ys[i]?.getD 0 := by
        rw [← sz]
        exact (shifted _ bs (ts.length+i) 0 0).trans
          ((shifted _ ts i 0 0).trans (coord _ _ _ m))
      exact (read_at e).trans (read_at e').symm
    rfl
  | add _ _ h j | mul _ _ h j =>
    rw [expr,Term.eval,Term.eval,h (fun _ m => ok _ (List.mem_append_left _ m)),
      j (fun _ m => ok _ (List.mem_append_right _ m))]

end EH26.Frame.Support56
