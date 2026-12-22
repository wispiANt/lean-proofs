module

public import EH26.SweepScalar

/-! Scalar sign tests, including constant folding. A tree may branch on
a polynomial sign and return values of any type. This permits adaptive
arithmetic on a coefficient list before we know its actual degree. -/

@[expose] public section
namespace EH26.Sweep.Scalar.Field

inductive Sign where
  | neg | zero | pos
  deriving DecidableEq, Repr

namespace Sign

def val : Sign → Int
  | neg => -1
  | zero => 0
  | pos => 1

def flip : Sign → Sign
  | neg => pos
  | zero => zero
  | pos => neg

def ofInt (z : Int) := if z < 0 then neg else if z = 0 then zero else pos

end Sign

def intOps : Ops Int := ⟨id,Int.add,Int.mul,Int.lt⟩

/-- Constant folding keeps sign tests with known results from generating
three separate continuations during repeated elimination. -/
def plus : Term → Term → Term
  | .int a, .int b => .int (a + b)
  | .int a, b => if a = 0 then b else .add (.int a) b
  | a, .int b => if b = 0 then a else .add a (.int b)
  | a, b => .add a b

def times : Term → Term → Term
  | .int a, .int b => .int (a * b)
  | .int a, b =>
    if a = 0 then .int 0 else if a = 1 then b else .mul (.int a) b
  | a, .int b =>
    if b = 0 then .int 0 else if b = 1 then a else .mul a (.int b)
  | a, b => .mul a b

def symbolic : Ops Term := ⟨.int, plus, times, fun _ _ => False⟩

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

inductive Tree (A : Type) where
  | leaf (a : A)
  | ask (p : Term) (next : Sign → Tree A)

namespace Tree

def read (o : Ops F) (s : F → Sign) (x : Env F) : Tree A → A
  | .leaf a => a
  | .ask p next => read o s x (next (s (p.eval o x)))

abbrev run (g : Ground o) (e : Env F) (t : Tree A) := read o g.sgn e t

def branch (p : Term) (next : Sign → Tree A) : Tree A :=
  match p with
  | .int n => next (Sign.ofInt n)
  | t => .ask t next

@[simp] theorem run_leaf (a : A) : run g e (.leaf a) = a := rfl

@[simp] theorem run_ask (p : Term) (f : Sign → Tree A) :
    run g e (.ask p f) = run g e (f (g.sgn (p.eval o e))) := rfl

@[simp] theorem run_branch (p : Term) (f : Sign → Tree A) :
    run g e (.branch p f) = run g e (f (g.sgn (p.eval o e))) := by
  cases p <;> first | rfl | simp [branch,Term.eval,g.sign]

def bind (t : Tree A) (f : A → Tree B) : Tree B :=
  match t with
  | .leaf a => f a
  | .ask p next => .ask p fun s => bind (next s) f

@[simp] theorem run_bind (t : Tree A) (f : A → Tree B) :
    run g e (t.bind f) = run g e (f (run g e t)) := by
  induction t <;> simp_all [bind]

def either (t u : Tree Bool) := t.bind fun b => if b then .leaf true else u

@[simp] theorem run_either (t u : Tree Bool) :
    run g e (t.either u) = true ↔ run g e t = true ∨ run g e u = true := by
  cases h : run g e t <;> simp [either,h]

def choose (f : Sign → Tree Bool) :=
  (f .neg).bind fun b => if b then .leaf true else
    (f .zero).bind fun c => if c then .leaf true else f .pos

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

/-- After projection of a matrix block, the remaining depth-zero
coordinates are all interpreted as zero. -/
def lower : Term → Term
  | .int n => .int n
  | .var 0 _ _ => .int 0
  | .var (n+1) i j => .var n i j
  | .add a b => plus (lower a) (lower b)
  | .mul a b => times (lower a) (lower b)

def drop : Tree A → Tree A
  | .leaf a => .leaf a
  | .ask p f => branch (lower p) fun s => drop (f s)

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

def finish (t : Tree A) := t.read intOps Sign.ofInt (empty intOps)

theorem finish_eq (t : Tree A) : t.finish = run g (empty o) t := by
  induction t with
  | leaf => rfl
  | ask p next ih =>
    rw [run_ask,empty_eval g,g.sign]
    exact ih _

end Tree
end EH26.Sweep.Scalar.Field
