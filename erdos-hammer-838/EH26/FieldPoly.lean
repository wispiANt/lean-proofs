module

public import EH26.FieldTree

/-! Dense univariate polynomials, constant coefficient first. None of
the list operations requires decidable equality on the coefficient ring. -/

@[expose] public section
namespace EH26.Sweep.Scalar.Field

variable {F : Type} {o : Ops F} (g : Ground o) (e : Env F)

structure Ring {F : Type} (o : Ops F) extends Ground o where
  mul_add : ∀ a b c, o.mul a (o.add b c) = o.add (o.mul a b) (o.mul a c)
  add_mul : ∀ a b c, o.mul (o.add a b) c = o.add (o.mul a c) (o.mul b c)
  mul_assoc : ∀ a b c, o.mul (o.mul a b) c = o.mul a (o.mul b c)
  add_pairs : ∀ a b c d, o.add (o.add a b) (o.add c d) = o.add (o.add a c) (o.add b d)
  sign_mul : ∀ a b, (sgn (o.mul a b)).val = (sgn a).val * (sgn b).val

theorem Ring.mul_comm (r : Ring o) (x y : F) : o.mul x y = o.mul y x := by
  simpa only [r.mul_one] using r.mul_left x y (o.int 1)

theorem Ring.add_comm (r : Ring o) (x y : F) : o.add x y = o.add y x := by
  simpa only [r.add_zero,r.zero_add] using r.add_pairs (o.int 0) x y (o.int 0)

theorem Ring.add_assoc (r : Ring o) (x y z : F) :
    o.add (o.add x y) z = o.add x (o.add y z) := by
  simpa only [r.add_zero,r.zero_add] using r.add_pairs x y (o.int 0) z

theorem Ring.sub_self (r : Ring o) (x : F) :
    o.add x (o.mul (o.int (-1)) x) = o.int 0 :=
  (r.toGround.sgn_zero _).mp ((r.equal x x).mpr rfl)

abbrev Cell := Nat × Nat

def put (e : Env F) (u : Cell) (x : F) : Env F := fun l i j =>
  if l = 0 ∧ (i,j) = u then x else e l i j

namespace Poly

def add (o : Ops F) : List F → List F → List F
  | [], q => q
  | a::p, [] => a::p
  | a::p, b::q => o.add a b :: add o p q

def scale (o : Ops F) (a : F) (p : List F) := p.map (o.mul a)

def mul (o : Ops F) : List F → List F → List F
  | [], _ => []
  | a::p, q => add o (scale o a q) (o.int 0 :: mul o p q)

def diff (o : Ops F) (n : Nat) : List F → List F
  | [] => []
  | a::p => o.mul (o.int n) a :: diff o (n+1) p

def deriv (o : Ops F) (p : List F) := diff o 1 p.tail

def eval (o : Ops F) (x : F) : List F → F
  | [] => o.int 0
  | a::p => o.add a (o.mul x (eval o x p))

def spec (o : Ops F) (e : Env F) (p : List Term) : List F := p.map (Term.eval o e)

@[simp] theorem spec_nil : spec o e [] = [] := rfl

@[simp] theorem spec_cons (a : Term) (p : List Term) :
    spec o e (a::p) = a.eval o e :: spec o e p := rfl

@[simp] theorem spec_rev (p : List Term) :
    spec o e p.reverse = (spec o e p).reverse := List.map_reverse ..

@[simp] theorem spec_length (p : List Term) : (spec o e p).length = p.length := List.length_map _

include g

theorem spec_add (p q : List Term) :
    spec o e (add symbolic p q) = add o (spec o e p) (spec o e q) := by
  induction p generalizing q with
  | nil => rfl
  | cons a p ih =>
    cases q with
    | nil => rfl
    | cons b q =>
      simp only [add,spec_cons,ih]
      rw [show symbolic.add a b = plus a b by rfl,plus_eval g]

theorem spec_scale (a : Term) (p : List Term) :
    spec o e (scale symbolic a p) = scale o (a.eval o e) (spec o e p) := by
  simp [spec,scale,List.map_map,Function.comp_def,show symbolic.mul = times by rfl,times_eval g]

theorem spec_mul (p q : List Term) :
    spec o e (mul symbolic p q) = mul o (spec o e p) (spec o e q) := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [mul,spec_add g,spec_scale g,spec_cons,ih]
    rfl

theorem spec_diff (p : List Term) (n : Nat) :
    spec o e (diff symbolic n p) = diff o n (spec o e p) := by
  induction p generalizing n with
  | nil => rfl
  | cons a p ih =>
    simp only [diff,spec_cons,ih,show symbolic.mul = times by rfl,times_eval g]
    rfl

theorem spec_deriv (p : List Term) :
    spec o e (deriv symbolic p) = deriv o (spec o e p) := by
  cases p <;> exact spec_diff g e _ _

omit g
variable (r : Ring o) (x : F)
include r

theorem eval_add (p q : List F) :
    eval o x (add o p q) = o.add (eval o x p) (eval o x q) := by
  induction p generalizing q with
  | nil => simp [eval,add,r.zero_add]
  | cons a p ih =>
    cases q with
    | nil => simp [eval,add,r.add_zero]
    | cons b q => simp only [eval,add,ih,r.mul_add]; exact r.add_pairs ..

theorem eval_scale (a : F) (q : List F) :
    eval o x (scale o a q) = o.mul a (eval o x q) := by
  induction q with
  | nil => simp [eval,scale,r.mul_zero]
  | cons b q ih =>
    change eval o x (o.mul a b :: scale o a q) = _
    rw [eval,ih,eval,r.mul_add,r.mul_left x a]

theorem eval_mul (p q : List F) :
    eval o x (mul o p q) = o.mul (eval o x p) (eval o x q) := by
  induction p with
  | nil => simp [eval,mul,r.zero_mul]
  | cons a p ih =>
    rw [mul,eval_add r,eval_scale r,eval,r.zero_add,ih,eval,r.add_mul,r.mul_assoc]

theorem eval_scalar (a : F) : eval o x [a] = a := by simp [eval,r.mul_zero,r.add_zero]

/-- Collect a term in the selected coordinate. All other variables
remain symbolic coefficients. -/
def collect (u : Cell) : Term → List Term
  | .int n => [.int n]
  | .var l i j =>
    if l = 0 ∧ (i,j) = u then [.int 0,.int 1] else [.var l i j]
  | .add a b => add symbolic (collect u a) (collect u b)
  | .mul a b => mul symbolic (collect u a) (collect u b)

theorem collect_eval (u : Cell) (a : Term) :
    eval o x (spec o e (collect u a)) = a.eval o (put e u x) := by
  induction a with
  | int n => exact eval_scalar r _ _
  | var l i j =>
    by_cases h : l = 0 ∧ (i,j) = u
    · simp [collect,h,Term.eval,put,eval,r.mul_zero,r.zero_add,r.add_zero,r.mul_one]
    · simp [collect,h,Term.eval,put,eval,r.mul_zero,r.add_zero]
  | add a b ha hb => rw [collect,spec_add r.toGround,eval_add r,ha,hb,Term.eval]
  | mul a b ha hb => rw [collect,spec_mul r.toGround,eval_mul r,ha,hb,Term.eval]

end Poly
end EH26.Sweep.Scalar.Field
