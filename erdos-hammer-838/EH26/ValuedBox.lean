module

public import EH26.ValuedCofinal

/-! Simultaneous upper bounds on magnitude and reciprocal magnitude.
Existence at the two prescribed values is equivalent to truth on two
successive cofinal tails. No uniform choice of representatives required. -/

@[expose] public section
namespace EH26.Valued
open Std Lean.Grind EH26.Frame EH26.Frame.Linear
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field EH26.Sweep.Scalar.Field.Uni
open scoped Classical
variable {F G : Type} [Lean.Grind.Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F]
  [OrderedRing F] [IntModule G] [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G]
  [OrderedAdd G] {v : Valuation F G}

open Natural (mag mag_pos)

def Box (x r s : F) := mag x ≤ r ∧ 1 ≤ s * mag x

theorem box_value {x r s : F} {g : G} (a : In v g r) (b : In v (-g) s)
    (h : Box x r s) : x ≠ 0 ∧ v.val x = g := by
  have p := OrderedRing.zero_lt_one (R:=F)
  have nx : x ≠ 0 := by
    intro z
    have t := h.2
    rw [z,show mag (0:F) = 0 by unfold mag; grind,Semiring.mul_zero] at t
    grind
  have lo := v.mono p h.2
  have hi := v.mono (mag_pos nx) h.1
  rw [v.one,v.mul (Preorder.ne_of_gt b.1) (Preorder.ne_of_gt (mag_pos nx)),b.2,mag_eq] at lo
  rw [a.2,mag_eq] at hi
  exact ⟨nx,by grind⟩

theorem box_late {x : F} {g : G} (n : x ≠ 0) (e : v.val x = g) :
    Late v g fun r => Late v (-g) fun s => Box x r s := by
  have p := mag_pos n
  refine ⟨mag x,⟨p,(mag_eq _ _).trans e⟩,fun r _ hr => ?_⟩
  refine ⟨(mag x)⁻¹,⟨Lean.Grind.Field.IsOrdered.inv_pos_iff.mpr p,?_⟩,fun s _ hs => ⟨hr,?_⟩⟩
  · rw [inv_value (Preorder.ne_of_gt p),mag_eq,e]
  · have := OrderedRing.mul_le_mul_of_nonneg_right hs (Preorder.le_of_lt p)
    rwa [Lean.Grind.Field.inv_mul_cancel (Preorder.ne_of_gt p)] at this

theorem box_iff {X : Type} (t : X → F) (p : X → Prop) (v : Valuation F G) (g : G) :
    (∃ x, p x ∧ value v (t x) = g) ↔
    (g = 0 ∧ ∃ x, p x ∧ t x = 0) ∨
      Late v g (fun r => Late v (-g) (fun s => ∃ x, p x ∧ Box (t x) r s)) := by
  constructor
  · rintro ⟨x,h,k⟩
    unfold value at k
    split at k
    · exact .inl ⟨k.symm,x,h,by assumption⟩
    · rename_i n
      exact .inr ((box_late n k).mono fun _ _ w => w.mono fun _ _ z => ⟨x,h,z⟩)
  · rintro (⟨z,x,h,m⟩|l)
    · exact ⟨x,h,by rw [value,if_pos m,z]⟩
    obtain ⟨r,hr,t'⟩ := l.get
    obtain ⟨s,hs,x,h,b⟩ := t'.get
    obtain ⟨n,e⟩ := box_value hr hs b
    exact ⟨x,h,by rw [value,if_neg n,e]⟩

def covers (a r s : Term) : Sentence :=
  .both (.neg (.less r a)) (.neg (.less (.mul s a) (.int 1)))

def box (a r s : Term) : Sentence :=
  .neg (.both (.neg (covers a r s)) (.neg (covers (.mul (.int (-1)) a) r s)))

theorem box_eq (e : Env F) (a r s : Term) (ps : 0 < s.eval (ops F) e) :
    (box a r s).holds (ops F) e ↔
      Box (a.eval (ops F) e) (r.eval (ops F) e) (s.eval (ops F) e) := by
  letI : IntCast F := Lean.Grind.Ring.intCast
  simp only [box,covers,Sentence.holds,Term.eval,show (ops F).lt = (· < ·) by rfl,show (ops F).mul = (· * ·) by rfl,show (ops F).int = Int.cast by rfl,Lean.Grind.Ring.intCast_neg,
    Lean.Grind.Ring.intCast_one,Box,mag]
  generalize a.eval (ops F) e = x
  have p := OrderedRing.zero_lt_one (R:=F)
  generalize r.eval (ops F) e = y
  generalize s.eval (ops F) e = z at ps ⊢
  rw [show -1*x = -x by grind,show z * -x = -(z*x) by grind]
  split
  · rename_i h
    have := OrderedRing.mul_pos ps h
    grind
  · rename_i h
    have := OrderedRing.mul_le_mul_of_nonneg_left (show x ≤ 0 by grind) (Preorder.le_of_lt ps)
    rw [Semiring.mul_zero] at this
    grind

end EH26.Valued
