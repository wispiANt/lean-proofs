module

public import EH26.FieldPoly

/-! A division-free whole-line Cauchy index routine. Coefficients inside
this module are in *descending* order. One step either removes a zero
or cancels a leading term, swapping numerator and denominator first if
necessary. Only signs of parameter polynomials are queried. -/

@[expose] public section
namespace EH26.Sweep.Scalar.Field
open Poly Tree

variable {F : Type} {o : Ops F}

namespace Euclid

/-- If a::p is the denominator and b::q the numerator, drop the leading
zero of a (b::q) - b X^(|q|-|p|) (a::p). -/
def cancel (o : Ops F) (a b : F) : List F → List F → List F
  | _, [] => []
  | [], c::q => scale o a (c::q)
  | d::p, c::q =>
    o.add (o.mul a c) (o.mul (o.int (-1)) (o.mul b d)) :: cancel o a b p q

@[simp] theorem cancel_length (a b : F) (p q : List F) :
    (cancel o a b p q).length = q.length := by
  induction q generalizing p <;> cases p <;> simp_all [cancel,scale]

theorem spec_cancel (g : Ground o) (e : Env F) (a b : Term) (p q : List Term) :
    spec o e (cancel symbolic a b p q) =
      cancel o (a.eval o e) (b.eval o e) (spec o e p) (spec o e q) := by
  induction q generalizing p with
  | nil => cases p <;> rfl
  | cons c q ih =>
    cases p with
    | nil => exact spec_scale g e a (c::q)
    | cons d p =>
      simp only [cancel,spec_cons,ih,show symbolic.add = plus by rfl,
        show symbolic.mul = times by rfl,plus_eval g,times_eval g]
      rfl

def jump (s t : Sign) (m n : Nat) : Int :=
  if (m+n)%2 = 1 then s.val * t.val else 0

/-- Analytical input about the Cauchy index of q/p. The cancellation
identity uses invariance under adding a multiple of the denominator,
and scaling by a nonzero coefficient contributes its sign. -/
structure Laws {F : Type} (o : Ops F) extends Ring o where
  index : List F → List F → Int
  emptyLeft : ∀ q, index [] q = 0
  emptyRight : ∀ p, index p [] = 0
  stripLeft : ∀ a p q, sgn a = .zero → index (a::p) q = index p q
  stripRight : ∀ b p q, sgn b = .zero → index p (b::q) = index p q
  reduce : ∀ a b (p q : List F), sgn a ≠ .zero → p.length ≤ q.length →
    index (a::p) (b::q) = (sgn a).val * index (a::p) (cancel o a b p q)
  invert : ∀ a b p q, sgn a ≠ .zero → sgn b ≠ .zero →
    index (a::p) (b::q) =
      jump (sgn a) (sgn b) p.length q.length - index (b::q) (a::p)

def step : Nat → List Term → List Term → Tree Int
  | 0, _, _ => .leaf 0
  | _+1, [], _ => .leaf 0
  | _+1, _::_, [] => .leaf 0
  | fuel+1, a::p, b::q =>
    branch a fun s =>
      if s = .zero then step fuel p (b::q) else
      branch b fun t =>
        if t = .zero then step fuel (a::p) q else
        if p.length ≤ q.length then
          (step fuel (a::p) (cancel symbolic a b p q)).bind fun z => .leaf (s.val * z)
        else
          (step fuel (b::q) (cancel symbolic b a q p)).bind fun z =>
            .leaf (jump s t p.length q.length - t.val * z)

variable (h : Laws o) (e : Env F)

theorem step_eq (n : Nat) (p q : List Term) (hn : p.length + q.length ≤ n) :
    run h.toGround e (step n p q) = h.index (spec o e p) (spec o e q) := by
  induction n generalizing p q with
  | zero =>
    have hp : p = [] := List.length_eq_zero_iff.mp (by omega)
    subst p
    simp [step,h.emptyLeft]
  | succ n ih =>
    cases p with
    | nil => simp [step,h.emptyLeft]
    | cons a p =>
      cases q with
      | nil => simp [step,h.emptyRight]
      | cons b q =>
        simp only [List.length_cons] at hn
        rw [step,run_branch]
        by_cases ha : h.sgn (a.eval o e) = .zero
        · rw [if_pos ha,ih _ _ (by simp; omega),spec_cons e a,h.stripLeft _ _ _ ha]
        rw [if_neg ha,run_branch]
        by_cases hb : h.sgn (b.eval o e) = .zero
        · rw [if_pos hb,ih _ _ (by simp; omega),spec_cons e b,h.stripRight _ _ _ hb]
        rw [if_neg hb]
        by_cases le : p.length ≤ q.length
        · rw [if_pos le,run_bind,run_leaf,ih _ _ (by simp; omega),spec_cancel h.toGround,
              spec_cons,spec_cons,h.reduce _ _ _ _ ha (by simpa)]
        · rw [if_neg le,run_bind,run_leaf,ih _ _ (by simp; omega),spec_cancel h.toGround,
              spec_cons,spec_cons,h.invert _ _ _ _ ha hb,
              h.reduce _ _ _ _ hb (by simp; omega),spec_length,spec_length]

/-- Input polynomials here revert to ascending order. -/
def compute (p q : List Term) : Tree Int :=
  step (p.length + q.length) p.reverse q.reverse

theorem compute_eq (p q : List Term) :
    run h.toGround e (compute p q) =
      h.index (spec o e p).reverse (spec o e q).reverse := by
  rw [compute,step_eq _ _ _ _ _ (by simp),spec_rev,spec_rev]

end Euclid
end EH26.Sweep.Scalar.Field
