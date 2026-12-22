module

public import EH26.FieldProject

/-! A parameter-free Boolean procedure on the exact sweep syntax.
Semantic correctness uses Line.Laws, a package of mathematical facts
about an ordered ring and its univariate polynomials. -/

@[expose] public section
namespace EH26.Sweep.Scalar.Field
open Tree

def atom (a b : Term) (want : Sign) : Tree Bool :=
  branch (plus a (times (.int (-1)) b)) fun s => .leaf (decide (s = want))

def compile : Sentence → Tree Bool
  | .truth b => .leaf b
  | .equal a b => atom a b .zero
  | .less a b => atom a b .neg
  | .neg p => (compile p).bind fun b => .leaf (!b)
  | .both p q => (compile p).bind fun b => if b then compile q else .leaf false
  | .ex k d p => block k d (compile p)

def check (p : Sentence) : Bool := (compile p).finish

variable {F : Type} {o : Ops F} (h : Line.Laws o)

theorem compile_iff (e : Env F) (p : Sentence) :
    run h.toGround e (compile p) = true ↔ p.holds o e := by
  induction p generalizing e with
  | truth => rfl
  | equal a b =>
    simp [compile,atom,plus_eval h.toGround,times_eval h.toGround,Term.eval,
      Sentence.holds,h.equal]
  | less a b =>
    simp [compile,atom,plus_eval h.toGround,times_eval h.toGround,Term.eval,
      Sentence.holds,h.less]
  | neg p ih => simp [compile,Sentence.holds,← ih]
  | both p q hp hq =>
    rw [compile,run_bind,Sentence.holds,← hp,← hq]
    split <;> simp_all
  | ex k d p ih => simp only [compile,block_iff,Sentence.holds,ih]

include h in
theorem check_iff (p : Sentence) : check p = true ↔ p.holds o (empty o) :=
  by rw [check,finish_eq h.toGround,compile_iff]

end EH26.Sweep.Scalar.Field
