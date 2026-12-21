module

public import BM.Statement
public import EH26.SweepScalar

@[expose] public section

/-! Scalar sign tests, including constant folding. A tree may branch on
a polynomial sign and return values of any type. This permits adaptive
arithmetic on a coefficient list before we know its actual degree. -/
namespace EH26.Sweep.Scalar.Field

namespace Sign

end Sign

structure Ground {F : Type} (o : Ops F) where
  sgn : F → Sign
  add : ∀ a b, o.add (o.int a) (o.int b) = o.int (a+b)
  mul : ∀ a b, o.mul (o.int a) (o.int b) = o.int (a*b)
  add_zero : ∀ a, o.add a (o.int 0) = a
  zero_add : ∀ a, o.add (o.int 0) a = a
  zero_mul : ∀ a, o.mul (o.int 0) a = o.int 0
  mul_zero : ∀ a, o.mul a (o.int 0) = o.int 0
  mul_one : ∀ a, o.mul a (o.int 1) = a
  mul_left : ∀ a b c, o.mul a (o.mul b c) = o.mul b (o.mul a c)
  sign : ∀ a, sgn (o.int a) = Sign.ofInt a
  equal : ∀ a b, sgn (o.add a (o.mul (o.int (-1)) b)) = .zero ↔ a = b
  less : ∀ a b, sgn (o.add a (o.mul (o.int (-1)) b)) = .neg ↔ o.lt a b

variable {F A B : Type} {o : Ops F} (g : Ground o) (e : Env F)

include g in
theorem Ground.one_mul (x : F) : o.mul (o.int 1) x = x := by
  rw [← g.mul_one x,g.mul_left,g.mul_one,g.mul_one]

theorem Ground.sgn_zero (x : F) : g.sgn x = .zero ↔ x = o.int 0 := by
  simpa only [g.mul_zero,g.add_zero] using g.equal x (o.int 0)

include g in
theorem plus_eval (a b : Term) :
    (plus a b).eval o e = o.add (a.eval o e) (b.eval o e) := by
  cases a <;> cases b <;> first | rfl | exact (g.add _ _).symm |
    (simp only [plus]; split <;> simp_all [Term.eval,g.zero_add,g.add_zero])

include g in
theorem times_eval (a b : Term) :
    (times a b).eval o e = o.mul (a.eval o e) (b.eval o e) := by
  cases a <;> cases b <;> first | rfl | exact (g.mul _ _).symm |
    (simp only [times]; split <;> try split
     all_goals simp_all [Term.eval,g.zero_mul,g.mul_zero,g.mul_one,g.one_mul])

namespace Tree

abbrev run (g : Ground o) (e : Env F) (t : Tree A) := read o g.sgn e t

@[simp] theorem run_leaf (a : A) : run g e (.leaf a) = a := rfl

@[simp] theorem run_ask (p : Term) (f : Sign → Tree A) :
    run g e (.ask p f) = run g e (f (g.sgn (p.eval o e))) := rfl

@[simp] theorem run_branch (p : Term) (f : Sign → Tree A) :
    run g e (.branch p f) = run g e (f (g.sgn (p.eval o e))) := by
  cases p <;> first | rfl | simp [branch,Term.eval,g.sign]

@[simp] theorem run_bind (t : Tree A) (f : A → Tree B) :
    run g e (t.bind f) = run g e (f (run g e t)) := by
  induction t <;> simp_all [bind]

def either (t u : Tree Bool) := t.bind fun b => if b then .leaf true else u

@[simp] theorem run_either (t u : Tree Bool) :
    run g e (t.either u) = true ↔ run g e t = true ∨ run g e u = true := by
  cases h : run g e t <;> simp [either,h]

@[simp] theorem run_choose (f : Sign → Tree Bool) :
    run g e (choose f) = true ↔ ∃ s, run g e (f s) = true := by
  have eq : choose f = (f .neg).either ((f .zero).either (f .pos)) := rfl
  rw [eq,run_either,run_either]
  constructor
  · rintro (h|h|h)
    · exact ⟨.neg,h⟩
    · exact ⟨.zero,h⟩
    · exact ⟨.pos,h⟩
  · rintro ⟨s,h⟩
    cases s <;> simp [h]

def pad (o : Ops F) (e : Env F) : Env F
  | 0, _, _ => o.int 0
  | l+1, i, j => e l i j

include g in
theorem lower_eval (a : Term) : (lower a).eval o e = a.eval o (pad o e) := by
  induction a with
  | var l i j => cases l <;> rfl
  | _ => simp_all [lower,Term.eval,plus_eval g,times_eval g]

theorem run_drop (t : Tree A) :
    run g e t.drop = run g (pad o e) t := by
  induction t <;> simp_all [drop,lower_eval g]

include g in
theorem empty_eval (p : Term) :
    p.eval o (empty o) = o.int (p.eval intOps (empty intOps)) := by
  induction p with
  | var => rfl
  | int => rfl
  | add a b ha hb => rw [Term.eval, ha, hb, g.add]; rfl
  | mul a b ha hb => rw [Term.eval, ha, hb, g.mul]; rfl

theorem finish_eq (t : Tree A) : t.finish = run g (empty o) t := by
  induction t with
  | leaf => rfl
  | ask p next ih =>
    rw [run_ask,empty_eval g,g.sign]
    exact ih _

end Tree
end EH26.Sweep.Scalar.Field
