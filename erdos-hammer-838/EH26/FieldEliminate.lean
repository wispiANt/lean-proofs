module

public import EH26.FieldDecide

/-! Quantifier elimination in the original syntax, with free parameters.
Tree execution remains the preferred path for deciding closed inputs. -/

@[expose] public section
namespace EH26.Sweep.Scalar.Field

def Free : Sentence → Prop
  | .truth _ | .equal _ _ | .less _ _ => True
  | .neg p => Free p
  | .both p q => Free p ∧ Free q
  | .ex _ _ _ => False

def select (a b c : Sentence) : Sentence :=
  .neg (.both (.neg (.both a b)) (.neg (.both (.neg a) c)))

def quoteTree : Tree Bool → Sentence
  | .leaf b => .truth b
  | .ask p f =>
    select (.less p (.int 0)) (quoteTree (f .neg))
      (select (.equal p (.int 0)) (quoteTree (f .zero)) (quoteTree (f .pos)))

def eliminate (p : Sentence) := quoteTree (compile p)

theorem quote_free (t : Tree Bool) : Free (quoteTree t) := by
  induction t <;> simp_all [quoteTree,select,Free]

theorem eliminate_free (p : Sentence) : Free (eliminate p) := quote_free _

variable {F : Type} {o : Ops F} (g : Ground o) (e : Env F)

theorem select_iff (a b c : Sentence) :
    (select a b c).holds o e ↔
      (a.holds o e ∧ b.holds o e) ∨ (¬a.holds o e ∧ c.holds o e) := by
  simp only [select,Sentence.holds]
  exact (not_congr not_or.symm).trans Classical.not_not

theorem Ground.negative (x : F) : g.sgn x = .neg ↔ o.lt x (o.int 0) := by
  simpa only [g.mul_zero,g.add_zero] using g.less x (o.int 0)

theorem quote_iff (t : Tree Bool) : (quoteTree t).holds o e ↔ t.run g e = true := by
  induction t with
  | leaf => rfl
  | ask p f ih =>
    simp only [quoteTree,select_iff,Sentence.holds,Term.eval,← g.negative,← g.sgn_zero,ih,Tree.run_ask]
    cases g.sgn (p.eval o e) <;> simp

theorem eliminate_iff (laws : Line.Laws o) (p : Sentence) :
    (eliminate p).holds o e ↔ p.holds o e :=
  (quote_iff laws.toGround e _).trans (compile_iff laws e p)

variable {K : Type} {k : Ops K}

/-- A map which preserves the scalar operations and reflects the
order and equality tests. No choice of an inverse is required. -/
structure Embedding {F K : Type} (o : Ops F) (k : Ops K) where
  map : F → K
  int : ∀ n, map (o.int n) = k.int n
  add : ∀ a b, map (o.add a b) = k.add (map a) (map b)
  mul : ∀ a b, map (o.mul a b) = k.mul (map a) (map b)
  lt : ∀ a b, k.lt (map a) (map b) ↔ o.lt a b
  eq : ∀ a b, map a = map b ↔ a = b

namespace Embedding
variable (i : Embedding o k)

def env (e : Env F) : Env K := fun n a b => i.map (e n a b)

theorem term (a : Term) : a.eval k (i.env e) = i.map (a.eval o e) := by
  induction a <;> simp_all [Term.eval,env,i.int,i.add,i.mul]

theorem free_iff (p : Sentence) (hp : Free p) :
    p.holds k (i.env e) ↔ p.holds o e := by
  induction p with
  | truth => rfl
  | equal a b => rw [Sentence.holds,Sentence.holds,i.term,i.term,i.eq]
  | less a b => rw [Sentence.holds,Sentence.holds,i.term,i.term,i.lt]
  | neg p ih => rw [Sentence.holds,Sentence.holds,ih hp]
  | both p q hp' hq' => rw [Sentence.holds,Sentence.holds,hp' hp.1,hq' hp.2]
  | ex => exact False.elim hp

/-- Elementary transfer of arbitrary open scalar formulas. -/
theorem holds_iff (h : Line.Laws o) (j : Line.Laws k) (p : Sentence) :
    p.holds k (i.env e) ↔ p.holds o e := by
  rw [← eliminate_iff _ j,← eliminate_iff e h p]
  exact i.free_iff e _ (eliminate_free p)

end Embedding
end EH26.Sweep.Scalar.Field
