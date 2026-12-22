module

public import EH26.FieldCancel

/-! Reduction to whole-line Cauchy-index identities. The two inputs
in each index below are its denominator, then its numerator. -/

@[expose] public section
namespace EH26.Sweep.Scalar.Field

variable {F P : Type} {o : Ops F} [Add P] [Mul P] [Neg P]

/-- Compare Polynomial.cauchyIndex_* and
Polynomial.cauchyIndex_univ_eq_add_cauchyIndex_neg_mod. -/
structure Cauchy {F : Type} (o : Ops F) (P : Type) [Add P] [Mul P] [Neg P]
    extends Algebra o P where
  index : P → P → Int
  rem : P → P → P
  zero_left : ∀ q, index (C (o.int 0)) q = 0
  zero_right : ∀ p, index p (C (o.int 0)) = 0
  add_multiple : ∀ p q r, index p (q + p*r) = index p q
  scale_right : ∀ a p q, index p (C a * q) = (sgn a).val * index p q
  neg_right : ∀ p q, index p (-q) = -index p q
  mod_right : ∀ p q, index p (rem q p) = index p q
  swap : ∀ p q, p ≠ C (o.int 0) → q ≠ C (o.int 0) →
    index p q = Euclid.jump (sgn (lc p)) (sgn (lc q)) (degree p) (degree q) +
      index q (-(rem p q))

namespace Cauchy
variable (r : Cauchy o P)

def idx (p q : List F) := r.index (r.H p.reverse) (r.H q.reverse)

theorem idx_reduce (a b : F) (p q : List F) (ha : r.sgn a ≠ .zero)
    (hle : p.length ≤ q.length) :
    r.idx (a::p) (b::q) = (r.sgn a).val * r.idx (a::p) (Euclid.cancel o a b p q) := by
  unfold idx
  rw [r.H_cancel _ _ _ _ hle,r.add_multiple,r.scale_right,← Int.mul_assoc]
  cases hs : r.sgn a <;> simp_all [Sign.val]

theorem idx_invert (a b : F) (p q : List F) (ha : r.sgn a ≠ .zero)
    (hb : r.sgn b ≠ .zero) :
    r.idx (a::p) (b::q) =
      Euclid.jump (r.sgn a) (r.sgn b) p.length q.length - r.idx (b::q) (a::p) := by
  obtain ⟨hpa,hp⟩ := r.H_leading a p.reverse ha
  obtain ⟨hqb,hq⟩ := r.H_leading b q.reverse hb
  unfold idx
  rw [List.reverse_cons,List.reverse_cons,r.swap,r.neg_right,r.mod_right,hpa,hqb,hp,hq,
      List.length_reverse,List.length_reverse,Int.sub_eq_add_neg]
  · rw [Ne,← r.lc_zero,hpa]
    exact fun he => ha ((r.toGround.sgn_zero _).mpr he)
  · rw [Ne,← r.lc_zero,hqb]
    exact fun he => hb ((r.toGround.sgn_zero _).mpr he)

def euclid : Euclid.Laws o where
  toRing := r.toRing
  index := r.idx
  emptyLeft q := r.zero_left _
  emptyRight p := r.zero_right _
  stripLeft a p q ha := by
    unfold idx
    rw [List.reverse_cons,r.H_strip _ _ ha]
  stripRight b p q hb := by
    unfold idx
    rw [List.reverse_cons,r.H_strip _ _ hb]
  reduce := r.idx_reduce
  invert := r.idx_invert

end Cauchy

/-- The sign sum at distinct roots. The zero polynomial is assigned
the empty root list. The analytical input is the whole-line
Sturm–Tarski formula, Polynomial.cauchyIndex_derivative_mul_univ. -/
structure Sturm {F : Type} (o : Ops F) (P : Type) [Add P] [Mul P] [Neg P]
    extends Cauchy o P where
  roots : P → List F
  query : ∀ p q, index p (D p * q) = ((roots p).map fun x => (sgn (value x q)).val).sum

namespace Sturm
variable (r : Sturm o P)

theorem sum_eq (q xs : List F) :
    (xs.map fun x => (r.sgn (r.value x (r.H q))).val).sum =
      Moments.total r.toGround q [] xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,ih,Moments.total,Moments.weight,Int.mul_one,r.eval_H]

def moments : Moments.Laws o where
  toLaws := r.euclid
  roots p := r.roots (r.H p)
  sturm p q := by
    change r.idx p.reverse (Poly.mul o (Poly.deriv o p) q).reverse = _
    rw [Cauchy.idx,List.reverse_reverse,List.reverse_reverse,r.H_mul,r.H_deriv,r.query]
    exact r.sum_eq _ _

end Sturm
end EH26.Sweep.Scalar.Field
