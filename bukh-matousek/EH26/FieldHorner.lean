module

public import EH26.FieldLine

@[expose] public section

/-! Interface to a univariate polynomial library over an infinite
ordered field. Read P as F[X], X as its indeterminate, and C as the
constant embedding. Horner evaluation connects this representation to
the dense lists used by the executable procedure. -/
namespace EH26.Sweep.Scalar.Field

variable {F P : Type} {o : Ops F}

variable [Add P] [Mul P]

structure Algebra {F : Type} (o : Ops F) (P : Type) [Add P] [Mul P] extends Ring o where
  C : F → P
  X : P
  value : F → P → F
  value_C : ∀ x a, value x (C a) = a
  value_X : ∀ x, value x X = x
  value_add : ∀ x p q, value x (p+q) = o.add (value x p) (value x q)
  value_mul : ∀ x p q, value x (p*q) = o.mul (value x p) (value x q)
  ext : ∀ p q, (∀ x, value x p = value x q) → p = q
  D : P → P
  D_const : ∀ a, D (C a) = C (o.int 0)
  D_step : ∀ a p, D (C a + X*p) = p + X*D p
  degree : P → Nat
  lc : P → F
  lc_zero : ∀ p, lc p = o.int 0 ↔ p = C (o.int 0)
  lc_const : ∀ a, lc (C a) = a
  degree_const : ∀ a, degree (C a) = 0
  lc_step : ∀ a p, p ≠ C (o.int 0) → lc (C a + X*p) = lc p
  degree_step : ∀ a p, p ≠ C (o.int 0) → degree (C a + X*p) = degree p + 1

namespace Algebra
variable (r : Algebra o P)

def H : List F → P
  | [] => r.C (o.int 0)
  | a::p => r.C a + r.X * H p

theorem eval_H (x : F) (p : List F) : r.value x (r.H p) = Poly.eval o x p := by
  induction p <;> simp_all [H,r.value_C,r.value_X,r.value_add,r.value_mul,Poly.eval]

theorem H_scalar (a : F) : r.H [a] = r.C a := by
  apply r.ext
  intro x
  rw [r.eval_H,Poly.eval_scalar r.toRing,r.value_C]

theorem H_mul (p q : List F) : r.H (Poly.mul o p q) = r.H p * r.H q := by
  apply r.ext
  intro x
  rw [r.eval_H,Poly.eval_mul r.toRing,r.value_mul,r.eval_H,r.eval_H]

theorem eval_diff (x : F) (n : Nat) (p : List F) :
    Poly.eval o x (Poly.diff o n p) =
      o.add (o.mul (o.int n) (Poly.eval o x p)) (o.mul x (r.value x (r.D (r.H p)))) := by
  induction p generalizing n with
  | nil => simp [Poly.diff,Poly.eval,H,r.D_const,r.value_C,r.mul_zero,r.add_zero]
  | cons a p ih =>
    rw [Poly.diff,Poly.eval,ih,Poly.eval,H,r.D_step,r.value_add,r.value_mul,r.value_X,r.eval_H]
    rw [Int.natCast_succ,← r.add,r.add_mul,r.toGround.one_mul,r.mul_add (o.int n)]
    rw [r.toRing.add_assoc,r.mul_add x (o.mul (o.int n) _),r.mul_left (o.int n) x]
    rw [r.toRing.add_assoc]

theorem H_deriv (p : List F) : r.H (Poly.deriv o p) = r.D (r.H p) := by
  cases p with
  | nil => exact (r.D_const _).symm
  | cons a p =>
    apply r.ext
    intro x
    change r.value x (r.H (Poly.diff o 1 p)) = r.value x (r.D (r.C a + r.X * r.H p))
    rw [r.eval_H,r.eval_diff,r.D_step,r.value_add,r.value_mul,r.value_X,r.eval_H]
    simp only [Int.natCast_one,r.toGround.one_mul]

theorem H_leading (a : F) (p : List F) (ha : r.sgn a ≠ .zero) :
    r.lc (r.H (p ++ [a])) = a ∧ r.degree (r.H (p ++ [a])) = p.length := by
  induction p with
  | nil => simp [r.H_scalar,r.lc_const,r.degree_const]
  | cons b p ih =>
    have hp : r.H (p ++ [a]) ≠ r.C (o.int 0) := by
      rw [Ne,← r.lc_zero,ih.1]
      exact fun h => ha ((r.toGround.sgn_zero _).mpr h)
    rw [List.cons_append,H,r.lc_step _ _ hp,r.degree_step _ _ hp,ih.1,ih.2,List.length_cons]
    exact ⟨rfl,rfl⟩

theorem H_strip (a : F) (p : List F) (ha : r.sgn a = .zero) :
    r.H (p ++ [a]) = r.H p := by
  rw [(r.toGround.sgn_zero _).mp ha]
  induction p with
  | nil => exact r.H_scalar _
  | cons b p ih => rw [List.cons_append,H,ih,H]

def infinity (left : Bool) (p : P) := Line.orient left (r.degree p) (r.sgn (r.lc p))

theorem lead_eq (left : Bool) (p : List F) :
    Line.lead r.toGround left p = r.infinity left (r.H p.reverse) := by
  induction p with
  | nil => simp [Line.lead,infinity,H,r.degree_const,r.lc_const,r.sign,Line.orient,Sign.ofInt]
  | cons a p ih =>
    rw [Line.lead,List.reverse_cons]
    split
    · rename_i h
      rw [r.H_strip _ _ h,ih]
    · rename_i h
      obtain ⟨he,hd⟩ := r.H_leading a p.reverse h
      rw [infinity,he,hd,List.length_reverse]

theorem lead_zero (p : List F) :
    Line.lead r.toGround false p.reverse = .zero ↔ r.H p = r.C (o.int 0) := by
  rw [r.lead_eq,List.reverse_reverse,infinity]
  exact (r.toGround.sgn_zero _).trans (r.lc_zero _)

end Algebra
end EH26.Sweep.Scalar.Field
