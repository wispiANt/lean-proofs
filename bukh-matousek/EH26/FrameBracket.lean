module

public import EH26.FrameCross

@[expose] public section

/-! The two-dimensional quotient used for adjoining one exterior
column. The determinant is only used through its Plücker law. -/
namespace EH26.Frame
open Lean.Grind Std
variable {F : Type} [Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F]
variable {P I : Type} [LE I] [LT I] [LawfulOrderLT I] [IsLinearOrder I]

def Plucker (B : P → P → F) := ∀ l i j r,
  B l j * B i r - B l i * B j r = B l r * B i j

omit [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F] in
theorem det2 (x y : P → F) : Plucker (fun i j => x i * y j - x j * y i) := by
  intro l i j r
  grind

structure Chart (B : P → P → F) (f : I → P) (l r : P) : Prop where
  plucker : Plucker B
  outer : 0 < B l r
  right : ∀ i, 0 < B (f i) r
  pairs : ∀ i j, i < j → 0 < B (f i) (f j)

namespace Chart
variable {B : P → P → F} {f : I → P} {l r : P}

def slope (B : P → P → F) (f : I → P) (l r : P) (i : I) :=
  B l (f i) / B (f i) r

omit [LE I] [LawfulOrderLT I] [IsLinearOrder I] in
theorem diff (h : Chart B f l r) (i j : I) :
    (slope B f l r j - slope B f l r i) * (B (f i) r * B (f j) r) =
      B l r * B (f i) (f j) := by
  have div (i : I) : slope B f l r i * B (f i) r = B l (f i) := by
    rw [slope,Field.div_eq_mul_inv,Semiring.mul_assoc,Field.inv_mul_cancel
      (Preorder.ne_of_gt (h.right i)),Semiring.mul_one]
  rw [← h.plucker l (f i) (f j) r]
  have := div i
  have := div j
  grind

omit [LE I] [LawfulOrderLT I] [IsLinearOrder I] in
theorem increasing (h : Chart B f l r) (i j : I) (ij : i < j) :
    slope B f l r i < slope B f l r j := by
  have p := OrderedRing.mul_pos h.outer (h.pairs i j ij)
  rw [← h.diff i j] at p
  have q := OrderedRing.mul_pos (h.right i) (h.right j)
  have pos : 0 < slope B f l r j - slope B f l r i := (Field.IsOrdered.mul_lt_mul_iff_of_pos_right q).mp
    (by rw [Semiring.zero_mul]; exact p)
  grind

omit [LE I] [LawfulOrderLT I] [IsLinearOrder I] in
theorem bounds (h : Chart B f l r) (n : Nat) (a b c e : I)
    (bound : B (f a) (f c) * B (f b) (f e) ≤ n • (B (f a) (f b) * B (f c) (f e))) :
    CrossBound n (slope B f l r a) (slope B f l r b) (slope B f l r c) (slope B f l r e) := by
  let u (i : I) := B (f i) r
  let t := slope B f l r
  let k := u a * u b * (u c * u e)
  have kp : 0 < k := OrderedRing.mul_pos (OrderedRing.mul_pos (h.right a) (h.right b))
    (OrderedRing.mul_pos (h.right c) (h.right e))
  have pair (i j x y : I) (eq : (u i * u j) * (u x * u y) = k) :
      (t j-t i)*(t y-t x)*k = B l r * B l r * (B (f i) (f j) * B (f x) (f y)) := by
    rw [← eq]
    have p : (t j-t i)*(u i*u j) = B l r * B (f i) (f j) := h.diff i j
    have q : (t y-t x)*(u x*u y) = B l r * B (f x) (f y) := h.diff x y
    grind
  have upper := OrderedRing.mul_le_mul_of_nonneg_right bound
    (Preorder.le_of_lt (OrderedRing.mul_pos h.outer h.outer))
  rw [Natural.mul_factor] at upper
  unfold CrossBound
  change (t c-t a)*(t e-t b) ≤ n • ((t b-t a)*(t e-t c))
  by_cases e' : (t c-t a)*(t e-t b) ≤ n • ((t b-t a)*(t e-t c))
  · exact e'
  have lt : n • ((t b-t a)*(t e-t c)) < (t c-t a)*(t e-t b) := by grind
  have contradiction := OrderedRing.mul_lt_mul_of_pos_right lt kp
  rw [Natural.mul_factor,pair a b c e rfl,pair a c b e (by unfold k; grind),
    CommSemiring.mul_comm (B l r * B l r),CommSemiring.mul_comm (B l r * B l r)] at contradiction
  exact False.elim (Preorder.not_ge_of_lt contradiction upper)

theorem grows (h : Chart B f l r) (dense : Dense I) {x y : I} (xy : x < y)
    (p q : F) (hom : ∀ n : Nat, q ≤ n • p → ∀ a b c e, a < b → b < c → c < e →
       B (f a) (f c) * B (f b) (f e) ≤ n • (B (f a) (f b) * B (f c) (f e))) :
    Tiny p q :=
  cross_growth dense xy (slope B f l r) h.increasing
    (fun n bound a b c e ab bc ce => h.bounds n a b c e (hom n bound _ _ _ _ ab bc ce))

end Chart
end EH26.Frame
