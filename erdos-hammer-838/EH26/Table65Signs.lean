module

public import EH26.Table64

/-! Coefficient signs need only compare concrete terms. The environment
is sampled exactly at the variables that occur. Equal normalized terms
have equal values for every assignment of matrix entries. -/

@[expose] public section
namespace EH26.Frame.Table65
open Trajectory Fill62
open Sweep.Scalar Sweep.Scalar.Field.Uni
variable {A B : Type} (C : Syntax60.Cert A B) (name : B → Nat)

def key (q : Code C) : Term :=
  Subst.term (fun d i j =>
    let e := q.1 d i j
    .var (name e.b) e.i.val e.j.val) q.2

def target (ps : List (Code C)) (signs : List Field.Sign) (q : Code C) : Field.Sign :=
  signs[(ps.map (key C name)).idxOf (key C name q)]?.getD .zero

variable {F : Type} [Lean.Grind.Field F] [LT F] (E : Coeff50.Entry C.layout → F)
    (decode : Nat → B) (h : ∀ b, decode (name b) = b)

def matrix : Env F :=
  fun d i j =>
    if hi : i < C.n then
      if hj : j < C.layout.dim (decode d) then E ⟨decode d,⟨i,hi⟩,⟨j,hj⟩⟩ else 0
    else 0

include h in
theorem key_eval (q : Code C) :
    (key C name q).eval (ops F) (matrix C E decode) = evalCode C E q := by
  apply Subst.eval
  intro d i j
  change matrix C E decode (name (q.1 d i j).b) (q.1 d i j).i.val (q.1 d i j).j.val = E (q.1 d i j)
  generalize q.1 d i j = e
  rcases e with ⟨b,i,j⟩
  let get := fun (x : B) (r k : Nat) => if hi : r < C.n then
    if hj : k < C.layout.dim x then E ⟨x,⟨r,hi⟩,⟨k,hj⟩⟩ else 0 else 0
  change get (decode (name b)) i.val j.val = _
  rw [h]
  simp only [get,i.isLt,j.isLt,dif_pos]

include h in
theorem target_ok (ps : List (Code C)) (q : Code C) (mem : q ∈ ps) :
    target C name ps (ps.map fun r => sign (evalCode C E r)) q = sign (evalCode C E q) := by
  let f := fun t : Term => sign (t.eval (ops F) (matrix C E decode))
  have eq : ps.map (fun r => sign (evalCode C E r)) = (ps.map (key C name)).map f := by
    simp only [List.map_map,Function.comp_def,f,key_eval C name E decode h]
  rw [target,eq,List.getElem?_map,Word53.lookup (List.mem_map_of_mem mem)]
  exact congrArg sign (key_eval C name E decode h q)

end EH26.Frame.Table65
