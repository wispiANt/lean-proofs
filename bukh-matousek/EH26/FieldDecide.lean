module

public import BM.Statement
public import EH26.FieldProject

@[expose] public section

/-! A parameter-free Boolean procedure on the exact sweep syntax.
Semantic correctness uses Line.Laws, a package of mathematical facts
about an ordered ring and its univariate polynomials. -/
namespace EH26.Sweep.Scalar.Field
open Tree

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

def decider : Decider o := ⟨check,check_iff h⟩

theorem transfer {K : Type} {k : Ops K} (g : Line.Laws k) (p : Sentence)
    (laws : Line.Laws o) : p.holds o (empty o) ↔ p.holds k (empty k) :=
  (check_iff laws p).symm.trans (check_iff g p)

end EH26.Sweep.Scalar.Field
