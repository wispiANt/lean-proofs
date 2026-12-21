module

public import EH26.FieldHorner

@[expose] public section

/-! Justifying the pseudo-division step in an abstract polynomial ring.
This removes the custom dense-list cancellation identity from the list
of library obligations. -/
namespace EH26.Sweep.Scalar.Field
variable {F P : Type} {o : Ops F}

def power (o : Ops F) (x : F) : Nat → F
  | 0 => o.int 1
  | n+1 => o.mul x (power o x n)

namespace Ring
variable (r : Ring o)
include r

theorem power_add (x : F) (m n : Nat) :
    power o x (m+n) = o.mul (power o x m) (power o x n) := by
  induction n with
  | zero => simp [power,r.mul_one]
  | succ n ih => rw [Nat.add_succ,power,ih,power,r.mul_left x]

theorem last_eval (x a : F) (p : List F) :
    Poly.eval o x (p ++ [a]) =
      o.add (o.mul (power o x p.length) a) (Poly.eval o x p) := by
  induction p with
  | nil => simp [Poly.eval,power,r.toGround.one_mul,r.mul_zero,r.add_zero]
  | cons b p ih =>
    rw [List.cons_append,Poly.eval,ih,r.mul_add,List.length_cons,power,r.mul_assoc,
        Poly.eval,r.add_comm b,r.add_assoc,r.add_comm (o.mul x (Poly.eval o x p)) b]

theorem cancel_eval (x a b : F) (p q : List F) (hle : p.length ≤ q.length) :
    Poly.eval o x (Euclid.cancel o a b p q).reverse =
      o.add (o.mul a (Poly.eval o x q.reverse))
        (o.mul (o.mul (power o x (q.length-p.length)) (o.mul (o.int (-1)) b))
          (Poly.eval o x p.reverse)) := by
  induction p generalizing q with
  | nil =>
    simp only [List.reverse_nil,Poly.eval,r.mul_zero,r.add_zero]
    cases q with
    | nil => simp [Euclid.cancel,Poly.eval,r.mul_zero]
    | cons c q =>
      rw [Euclid.cancel,Poly.scale,← List.map_reverse]
      exact Poly.eval_scale r _ _ _
  | cons d p ih =>
    cases q with
    | nil => simp at hle
    | cons c q =>
      simp only [List.length_cons,Nat.succ_le_succ_iff] at hle
      rw [Euclid.cancel,List.reverse_cons,r.last_eval,List.length_reverse,Euclid.cancel_length,
          ih _ hle,List.reverse_cons,r.last_eval,List.length_reverse,List.reverse_cons,
          r.last_eval,List.length_reverse,List.length_cons,List.length_cons,Nat.succ_sub_succ]
      rw [← r.mul_assoc (o.int (-1)),r.mul_add,r.add_pairs,r.mul_left _ a,
          r.mul_add a, r.mul_add (o.mul (power o x _) _)]
      have hp := r.power_add x (q.length-p.length) p.length
      rw [Nat.sub_add_cancel hle] at hp
      have group (b' : F) :
          o.mul (power o x q.length) (o.mul b' d) =
          o.mul (o.mul (power o x (q.length-p.length)) b') (o.mul (power o x p.length) d) := by
        rw [hp,r.mul_assoc,r.mul_left (power o x p.length),r.mul_assoc]
      rw [group]

end Ring

namespace Algebra
variable [Add P] [Mul P] (r : Algebra o P)

def powX : Nat → P
  | 0 => r.C (o.int 1)
  | n+1 => r.X * powX n

theorem value_powX (x : F) (n : Nat) : r.value x (r.powX n) = power o x n := by
  induction n <;> simp_all [powX,power,r.value_C,r.value_X,r.value_mul]

theorem H_cancel (a b : F) (p q : List F) (hle : p.length ≤ q.length) :
    r.H (Euclid.cancel o a b p q).reverse =
      r.C a * r.H (b::q).reverse +
        r.H (a::p).reverse * (r.powX (q.length-p.length) * r.C (o.mul (o.int (-1)) b)) := by
  have hz : r.sgn (o.add (o.mul a b) (o.mul (o.int (-1)) (o.mul b a))) = .zero :=
    (r.equal _ _).mpr (r.toRing.mul_comm _ _)
  have hstrip :
      r.H (Euclid.cancel o a b (a::p) (b::q)).reverse =
      r.H (Euclid.cancel o a b p q).reverse := by
    rw [Euclid.cancel,List.reverse_cons,r.H_strip _ _ hz]
  rw [← hstrip]
  apply r.ext
  intro x
  rw [r.eval_H,r.toRing.cancel_eval _ _ _ _ _ (by simpa),
      List.length_cons,List.length_cons,Nat.succ_sub_succ]
  simp only [r.value_add,r.value_mul,r.value_C,r.value_powX,r.eval_H]
  rw [r.toRing.mul_comm (Poly.eval o x (a::p).reverse)]

end Algebra
end EH26.Sweep.Scalar.Field
