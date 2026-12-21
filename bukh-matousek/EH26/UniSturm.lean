module

public import EH26.UniSum

@[expose] public section

/-! Whole-line reciprocity and Sturm–Tarski. -/
noncomputable section
namespace EH26.Sweep.Scalar.Field.Uni
open Std Lean.Grind
open scoped Classical
attribute [local instance] Semiring.natCast Lean.Grind.Ring.intCast
variable {F : Type} [Lean.Grind.Field F] [LE F] [LT F] [LawfulOrderLT F]
  [IsLinearOrder F] [OrderedRing F]

namespace P

theorem far_pair (b : Bool) (p q : P F) :
    ∃ y, before b 0 y ∧ (∀ x ∈ (p*q).roots, before b x y) ∧
      sg ((p*q) y) = (endSign b p).val * (endSign b q).val := by
  obtain ⟨u,s⟩ := far b p
  obtain ⟨v,t⟩ := far b q
  obtain ⟨y,h⟩ := bound b (0::u::v::(p*q).roots)
  refine ⟨y,h _ (by simp),fun x e => h x (by simp [e]),?_⟩
  rw [val_mul,sg_mul,sg,sg,s y (h _ (by simp)),t y (h _ (by simp))]

theorem mem_product {p q : P F} (hp : p ≠ 0) (hq : q ≠ 0) (x : F) :
    x ∈ (p*q).roots ↔ x ∈ p.roots ∨ x ∈ q.roots := by
  rw [mem,mem,mem,val_mul,and_iff_right (mul_ne hp hq),and_iff_right hp,and_iff_right hq]
  constructor
  · exact Lean.Grind.Field.of_mul_eq_zero
  · rintro (h|h) <;> rw [h] <;> grind

variable (iv : IVT F)
include iv

theorem sum_delta (p q : P F) (hp : p ≠ 0) (hq : q ≠ 0) :
    sum (p*q).roots (fun x => delta iv x p q) =
    2 * Euclid.jump (sign p.info.1) (sign q.info.1) p.info.2 q.info.2 := by
  obtain ⟨l,hl,u,e⟩ := far_pair true p q
  obtain ⟨r,hr,v,f⟩ := far_pair false p q
  change l < 0 at hl; change 0 < r at hr
  change ∀ x ∈ (p*q).roots, l < x at u
  change ∀ x ∈ (p*q).roots, x < r at v
  have k := mul_ne hp hq
  obtain ⟨xs,s,d,h⟩ := sorted _ (p*q).nodup
  have nzl : (p*q) l ≠ 0 := by
    intro t; have := u l ((mem _ _).mpr ⟨k,t⟩); grind
  have nzr : (p*q) r ≠ 0 := by
    intro t; have := v r ((mem _ _).mpr ⟨k,t⟩); grind
  have m : ∀ x, x ∈ xs ↔ l < x ∧ x < r ∧ (p*q) x = 0 := by
    intro x; rw [h]
    exact ⟨fun t => ⟨u _ t,v _ t,((mem _ _).mp t).2⟩,fun t => (mem _ _).mpr ⟨k,t.2.2⟩⟩
  rw [sum_expand (p*q).nodup d (fun x => (h x).mpr) (fun x t g => (g ((h x).mp t)).elim)]
  exact (telescope iv (p*q) xs l r (by grind) nzl nzr s m).trans
    (by rw [e,f,end_delta])

def index (p q : P F) := sum p.roots (fun a => contribution iv a p q)

theorem index_expand (p q : P F) (hp : p ≠ 0) (ys : List F) (d : ys.Nodup)
    (h : ∀ x ∈ p.roots, x ∈ ys) :
    index iv p q = sum ys (fun a => contribution iv a p q) := by
  apply sum_expand p.nodup d h
  intro x _ t
  rw [contribution,ite_eq_left (regular (p:=p) (a:=x)
    (fun e => t ((mem _ _).mpr ⟨hp,e⟩)) q)]

theorem reciprocity (p q : P F) (hp : p ≠ 0) (hq : q ≠ 0) :
    index iv p q + index iv q p =
    Euclid.jump (sign p.info.1) (sign q.info.1) p.info.2 q.info.2 := by
  rw [index_expand iv p q hp _ (p*q).nodup (fun x t => (mem_product hp hq _).mpr (.inl t)),
    index_expand iv q p hq _ (p*q).nodup (fun x t => (mem_product hp hq _).mpr (.inr t)),sum_add]
  have k := sum_delta iv p q hp hq
  have h (x : F) : delta iv x p q = 2 * (contribution iv x p q + contribution iv x q p) := by
    rw [swap_local iv x p q hp,Int.mul_comm,delta_even]
  simp only [h,sum_scale] at k
  omega

theorem index_scale (p q : P F) (a : F) :
    index iv p (C a * q) = sg a * index iv p q := by
  simp only [index,scale iv,sum_scale]

theorem index_neg (p q : P F) : index iv p (-q) = -index iv p q := by
  rw [show -q = C (-1)*q by apply ext; intro; simp only [val_neg,val_mul,val_C]; grind,
    index_scale,sg_neg OrderedRing.neg_one_lt_zero,Int.neg_one_mul]

theorem query (p q : P F) :
    index iv p (D p * q) = sum p.roots (fun a => sg (q a)) := by
  apply sum_eq
  intro a h; obtain ⟨u,v⟩ := (mem p a).mp h
  exact query_local iv u v q

theorem index_add (p q r : P F) : index iv p (q+p*r) = index iv p q := by
  apply sum_eq
  exact fun a h => add_multiple iv _ _ _ _ ((mem p a).mp h).1

/-- The adapter uses the remainder only inside an index. We take the
identity representative modulo the denominator. The executable step
itself performs pseudo-division on the coefficient lists. -/
def sturm : Sturm (ops F) (P F) where
  toAlgebra := algebra F
  index := index iv
  rem q _ := q
  zero_left q := by
    change index iv (C ((0:Int):F)) q = 0
    rw [Lean.Grind.Ring.intCast_zero]
    exact sum_zero _ _ (fun x h => (((mem 0 x).mp h).1 rfl).elim)
  zero_right p := by
    change index iv p (C ((0:Int):F)) = 0
    rw [Lean.Grind.Ring.intCast_zero]
    exact sum_zero _ _ (fun x _ => ite_eq_left (reg_zero x p))
  add_multiple := index_add iv
  scale_right a p q := index_scale iv p q a
  neg_right := index_neg iv
  mod_right _ _ := rfl
  swap p q hp hq := by
    change p ≠ C ((0:Int):F) at hp
    change q ≠ C ((0:Int):F) at hq
    rw [Lean.Grind.Ring.intCast_zero] at hp hq
    have h := reciprocity iv p q hp hq
    change index iv p q =
      Euclid.jump (sign p.info.1) (sign q.info.1) p.info.2 q.info.2 + index iv q (-p)
    rw [index_neg]
    omega
  roots := roots
  query := query iv

end P
end EH26.Sweep.Scalar.Field.Uni
