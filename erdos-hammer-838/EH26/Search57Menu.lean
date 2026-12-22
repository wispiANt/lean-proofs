module

public import EH26.Search57Rank

/-! A valued menu reads signs from the proposed observation
table and compares a linear row by the first nonzero coefficient in
decreasing symbol order. Each coefficient is a polynomial in the
shared direction matrix. -/

@[expose] public section
namespace EH26.Frame.Search57
open Valued.Indexed Valued.Indexed.Flat
open Sweep.Scalar Sweep.Scalar.Field Sweep.Scalar.Field.Uni

def either (a b : Sentence) : Sentence := .neg (.both (.neg a) (.neg b))

def negative : List Term → Sentence
  | [] => .truth false
  | t::ts => either (.less t (.int 0)) (.both (.equal t (.int 0)) (negative ts))

def below : List R → Prop
  | [] => False
  | x::xs => x < 0 ∨ (x = 0 ∧ below xs)

variable (e : Env R)

theorem negative_iff (ts : List Term) :
    (negative ts).holds (ops R) e ↔ below (ts.map (Term.eval (ops R) e)) := by
  induction ts with
  | nil => simp [negative,Sentence.holds,below]
  | cons t ts ih =>
    rw [negative,either,List.map_cons,below]
    simp only [Sentence.holds,ih,Term.eval]
    change ¬ ((¬ t.eval (ops R) e < 0) ∧ ¬ (t.eval (ops R) e = 0 ∧ _)) ↔ _
    grind

structure Coefficients where
  sign : Term → Sign
  values : Linear.Row → List Term

namespace Coefficients
variable (a : Coefficients)

def test : Valued.Menu Bool → Sentence
  | .leaf b => .truth b
  | .signAt t f => test (f (a.sign t))
  | .query r y n =>
    let p := negative (a.values r)
    either (.both p (test y)) (.both (.neg p) (test n))

def Matches (t : Table) : Valued.Menu Bool → Prop
  | .leaf _ => True
  | .signAt x f => a.sign x = t.signs x ∧ Matches t (f (a.sign x))
  | .query r y n => (below ((a.values r).map (Term.eval (ops R) e)) ↔ t.answers r = true) ∧
      Matches t y ∧ Matches t n

theorem test_iff (t : Table) (q : Valued.Menu Bool) (h : a.Matches e t q) :
    (a.test q).holds (ops R) e ↔ Valued.Menu.run t.signs t.answers q = true := by
  induction q with
  | leaf => rfl
  | signAt x f ih =>
    rw [test,Valued.Menu.run,← h.1]
    exact ih _ h.2
  | query r y n ih jh =>
    rw [test,either,Valued.Menu.run]
    simp only [Sentence.holds,negative_iff,h.1,ih h.2.1,jh h.2.2]
    cases t.answers r <;> simp

end Coefficients

variable {C : Type} (dataAt : Valued.Indexed.Key Unit → Code → Pattern C → Coefficients)

def atoms : Atoms C := fun k q a => (dataAt k q a).test q.menu

end EH26.Frame.Search57
