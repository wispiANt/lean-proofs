module

public import EH26.FieldIndex

/-! A division-free variant of sign determination at a finite set of
sample points. At a sign s ∈ {-1,0,1}, the three indicator polynomials
s²-s, 1-s², s²+s vanish off the requested sign and are positive on it.
Expanding them recursively needs two moments per constraint. -/

@[expose] public section
namespace EH26.Sweep.Scalar.Field
open Poly Tree

variable {F : Type} {o : Ops F}

abbrev Tests (F : Type) := List (List F × Sign)

def specialize (o : Ops F) (e : Env F) (c : Tests Term) : Tests F :=
  c.map fun t => (spec o e t.1,t.2)

@[simp] theorem specialize_cons (e : Env F) (p : List Term) (s : Sign) (c : Tests Term) :
    specialize o e ((p,s)::c) = (spec o e p,s)::specialize o e c := rfl

def Meets (g : Ground o) (x : F) (c : Tests F) : Prop :=
  ∀ t ∈ c, g.sgn (Poly.eval o x t.1) = t.2

@[simp] theorem meets_cons (g : Ground o) (x : F) (p : List F) (s : Sign) (c : Tests F) :
    Meets g x ((p,s)::c) ↔ g.sgn (Poly.eval o x p) = s ∧ Meets g x c := by
  simp [Meets]

namespace Moments

def factor (want seen : Sign) : Int :=
  if seen = want then (if want = .zero then 1 else 2) else 0

def weight (g : Ground o) (x : F) : Tests F → Int
  | [] => 1
  | (p,s)::c => factor s (g.sgn (Poly.eval o x p)) * weight g x c

def total (g : Ground o) (q : List F) (c : Tests F) : List F → Int
  | [] => 0
  | x::xs => (g.sgn (Poly.eval o x q)).val * weight g x c + total g q c xs

theorem weight_ok (g : Ground o) (x : F) (c : Tests F) :
    0 ≤ weight g x c ∧ (0 < weight g x c ↔ Meets g x c) := by
  induction c with
  | nil => simp [weight,Meets]
  | cons t c ih =>
    rcases t with ⟨p,s⟩
    rw [meets_cons,weight,factor,← ih.2]
    split
    · rename_i he
      simp only [he,true_and]
      split <;> omega
    · simp_all

theorem total_ok (r : Ring o) (c : Tests F) (xs : List F) :
    0 ≤ total r.toGround [o.int 1] c xs ∧
      (0 < total r.toGround [o.int 1] c xs ↔ ∃ x ∈ xs, Meets r.toGround x c) := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    have h := weight_ok r.toGround x c
    rw [total,eval_scalar r,r.sign]
    change 0 ≤ (1 : Int) * _ + _ ∧ (0 < (1 : Int) * _ + _ ↔ _)
    simp only [Int.one_mul,List.mem_cons,or_and_right,exists_or,exists_eq_left,← h.2,← ih.2]
    omega

/-- Use the first power as the second query except when testing zero. -/
def second (s : Sign) (q u : List F) := if s = .zero then q else u

def combine : Sign → Int → Int → Int
  | .neg, a, b => a - b
  | .zero, a, b => b - a
  | .pos, a, b => a + b

theorem contribution (s v : Sign) (z w : Int) :
    z * (factor s v * w) =
      combine s (z * v.val * v.val * w) ((if s = .zero then z else z * v.val) * w) := by
  cases s <;> cases v <;> simp [factor,Sign.val,combine,Int.mul_left_comm z 2,Int.neg_mul] <;> omega

theorem total_cons (r : Ring o) (q p : List F) (s : Sign) (c : Tests F) (xs : List F) :
    total r.toGround q ((p,s)::c) xs =
      combine s (total r.toGround (mul o (mul o q p) p) c xs)
        (total r.toGround (second s q (mul o q p)) c xs) := by
  induction xs with
  | nil => cases s <;> simp [total,combine]
  | cons x xs ih =>
    simp only [total,weight,ih,eval_mul r,r.sign_mul]
    rw [contribution]
    cases s <;> simp [combine,second,eval_mul r,r.sign_mul] <;> omega

/-- Sturm–Tarski expresses a sum over the distinct roots of P as
the index of P'Q/P. Take the empty list for the zero polynomial. -/
structure Laws {F : Type} (o : Ops F) extends Euclid.Laws o where
  roots : List F → List F
  sturm : ∀ p q, index p.reverse (Poly.mul o (deriv o p) q).reverse =
    total toGround q [] (roots p)

def expand (p q : List Term) : Tests Term → Tree Int
  | [] => Euclid.compute p (mul symbolic (deriv symbolic p) q)
  | (u,s)::c =>
    let v := mul symbolic q u
    (expand p (mul symbolic v u) c).bind fun a =>
      (expand p (second s q v) c).bind fun b => .leaf (combine s a b)

variable (h : Laws o) (e : Env F)

theorem expand_eq (p q : List Term) (c : Tests Term) :
    run h.toGround e (expand p q c) =
      total h.toGround (spec o e q) (specialize o e c) (h.roots (spec o e p)) := by
  induction c generalizing q with
  | nil =>
    rw [expand,Euclid.compute_eq h.toLaws,spec_mul h.toGround,spec_deriv h.toGround,h.sturm]
    rfl
  | cons t c ih =>
    rcases t with ⟨u,s⟩
    rw [specialize_cons,total_cons h.toRing]
    simp only [expand,run_bind,run_leaf,ih,spec_mul h.toGround]
    cases s <;> simp [second,spec_mul h.toGround]

def positive (p : List Term) (c : Tests Term) :=
  (expand p [.int 1] c).bind fun z => .leaf (decide (0 < z))

theorem positive_iff (p : List Term) (c : Tests Term) :
    run h.toGround e (positive p c) = true ↔
      ∃ x ∈ h.roots (spec o e p), Meets h.toGround x (specialize o e c) := by
  rw [positive,run_bind,run_leaf,decide_eq_true_eq,expand_eq]
  exact (total_ok h.toRing _ _).2

end Moments
end EH26.Sweep.Scalar.Field
