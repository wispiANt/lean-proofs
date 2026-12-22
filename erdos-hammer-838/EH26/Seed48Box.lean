module

public import EH26.MinimalDecode

/-! Bounded convention. Encode a finite table of field entries by
t/(1+|t|). A single scalar block recovers the same table in every test. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Seed48
open Std Trajectory EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
open scoped Classical
variable {F : Type} [Lean.Grind.Field F] [LT F]

def den (a : F) := if a < 0 then 1 + -a else 1+a
def box (a : F) := a / den a

def graph (a z : Term) :=
  let test := Sentence.less a (.int 0)
  let eqn := fun b => Sentence.equal (.mul z (.add (.int 1) b)) a
  Sentence.both (.neg (.both test (.neg (eqn (.mul (.int (-1)) a)))))
    (.neg (.both (.neg test) (.neg (eqn a))))

variable [LE F] [LawfulOrderLT F] [IsLinearOrder F] [Lean.Grind.OrderedRing F]
open Lean.Grind

theorem pos (a : F) : 0 < den a := by
  unfold den
  split <;> grind

theorem box_mul (a : F) : box a * den a = a := by
  rw [box,Field.div_eq_mul_inv,Semiring.mul_assoc,Field.inv_mul_cancel (Preorder.ne_of_gt (pos a)),
    Semiring.mul_one]

theorem small (a : F) : -1 < box a ∧ box a < 1 := by
  have p := Preorder.le_of_lt (pos a)
  have eq := box_mul a
  have left : -den a < a := by unfold den; split <;> grind
  have right : a < den a := by unfold den; split <;> grind
  constructor
  · apply Classical.byContradiction
    intro h
    have := OrderedRing.mul_le_mul_of_nonneg_right (show box a ≤ -1 by grind) p
    grind
  · apply Classical.byContradiction
    intro h
    have := OrderedRing.mul_le_mul_of_nonneg_right (show 1 ≤ box a by grind) p
    grind

theorem sign (a : F) : box a < 0 ↔ a < 0 := by
  have eq := box_mul a
  have p := pos a
  constructor
  · intro h
    exact eq ▸ (OrderedRing.mul_neg_of_neg_of_pos h p)
  · intro h
    apply Classical.byContradiction
    intro t
    have := OrderedRing.mul_le_mul_of_nonneg_right (show 0 ≤ box a by grind) (Preorder.le_of_lt p)
    grind

omit [IsLinearOrder F] [OrderedRing F] in
theorem cancel {z a b : F} (p : 0 < z) (e : z * a = z * b) : a = b := by
  have k := congrArg (fun u => z⁻¹ * u) e
  simp only [← Semiring.mul_assoc,Field.inv_mul_cancel (Preorder.ne_of_gt p),Semiring.one_mul] at k
  exact k

theorem inj {a b : F} (e : box a = box b) : a = b := by
  have sa := sign a
  have sb := sign b
  have ha := box_mul a
  have hb := box_mul b
  obtain ⟨lo,hi⟩ := small a
  rw [← e] at hb sb
  unfold den at ha hb
  by_cases p : a < 0
  · rw [if_pos p] at ha
    rw [if_pos (sb.mp (sa.mpr p))] at hb
    exact cancel (z:=1+box a) (by grind) (by grind)
  rw [if_neg p] at ha
  rw [if_neg (fun t => p (sa.mp (sb.mpr t)))] at hb
  exact cancel (z:=1 + -box a) (by grind) (by grind)

theorem graph_ok (e : Env F) (a z : Term) :
    (graph a z).holds (ops F) e ↔ z.eval (ops F) e = box (a.eval (ops F) e) := by
  let v := a.eval (ops F) e
  let u := z.eval (ops F) e
  have eq : u * den v = v ↔ u = box v := by
    constructor
    · intro h
      apply cancel (pos v)
      have k := box_mul v; grind
    · intro h; rw [h,box_mul]
  refine Iff.trans ?_ eq
  simp only [graph,Sentence.holds,Term.eval,ops,Ring.intCast_zero,Ring.intCast_neg,
    Ring.intCast_one,Ring.neg_mul,Semiring.one_mul]
  unfold den u v ops
  split <;> grind

end EH26.Frame.Seed48
