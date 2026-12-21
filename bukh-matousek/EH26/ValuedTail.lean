module

public import EH26.FrameCut
public import EH26.FrameValue
public import EH26.UniBase

@[expose] public section

/-! Cofinal tails inside a single positive valuation fiber. -/
namespace EH26.Valued
open Std Lean.Grind EH26.Frame EH26.Frame.Linear
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field EH26.Sweep.Scalar.Field.Uni
open scoped Classical
variable {F G : Type} [Lean.Grind.Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F]
  [OrderedRing F] [IntModule G] [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G]
  [OrderedAdd G] {v : Valuation F G}

def Onto (v : Valuation F G) := ∀ g, ∃ x, 0 < x ∧ v.val x = g

def In (v : Valuation F G) (g : G) (x : F) := 0 < x ∧ v.val x = g

def Late (v : Valuation F G) (g : G) (P : F → Prop) :=
  ∃ a, In v g a ∧ ∀ x, In v g x → a ≤ x → P x

variable {g : G} {P Q : F → Prop}

omit [LawfulOrderLT F] [OrderedRing F] [LT G] [LawfulOrderLT G] [IsLinearOrder G] [OrderedAdd G] in
theorem Late.get (p : Late v g P) : ∃ x, In v g x ∧ P x := by
  obtain ⟨x,h,k⟩ := p
  exact ⟨x,h,k x h (le_refl _)⟩

omit [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F] [LT G] [LawfulOrderLT G] [IsLinearOrder G] [OrderedAdd G] in
theorem Late.mono (p : Late v g P) (f : ∀ x, In v g x → P x → Q x) :
    Late v g Q := by
  obtain ⟨x,h,k⟩ := p
  exact ⟨x,h,fun y t u => f y t (k y t u)⟩

omit [LawfulOrderLT F] [OrderedRing F] [LT G] [LawfulOrderLT G] [IsLinearOrder G] [OrderedAdd G] in
theorem Late.and (p : Late v g P) (q : Late v g Q) :
    Late v g (fun x => P x ∧ Q x) := by
  obtain ⟨x,h,k⟩ := p
  obtain ⟨y,t,u⟩ := q
  rcases (show x ≤ y ∨ y ≤ x from le_total) with l | l
  · exact ⟨y,t,fun a b c => ⟨k a b (le_trans l c),u a b c⟩⟩
  exact ⟨x,h,fun a b c => ⟨k a b c,u a b (le_trans l c)⟩⟩

omit [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F] [LT G] [LawfulOrderLT G] [IsLinearOrder G] [OrderedAdd G] in
theorem Late.all (o : Onto v) (f : ∀ x, In v g x → P x) : Late v g P := by
  obtain ⟨x,k⟩ := o g
  exact ⟨x,k,fun y t _ => f y t⟩

theorem Late.const (o : Onto v) (g : G) (p : Prop) :
    Late v g (fun _ => p) ↔ p :=
  ⟨fun h => let ⟨_,_,k⟩ := h.get; k,fun h => .all o fun _ _ => h⟩

theorem Late.iff (h : Late v g fun x => P x ↔ Q x) : Late v g P ↔ Late v g Q :=
  ⟨fun p => (h.and p).mono fun _ _ t => t.1.mp t.2,
   fun q => (h.and q).mono fun _ _ t => t.1.mpr t.2⟩

omit [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F] in
theorem inv_value {x : F} (nx : x ≠ 0) : v.val x⁻¹ = -v.val x := by
  have e := Lean.Grind.Field.mul_inv_cancel nx
  have n : x⁻¹ ≠ 0 := by
    intro h
    rw [h,Semiring.mul_zero] at e
    exact Lean.Grind.Field.zero_ne_one e
  have h := v.mul nx n
  rw [e,v.one] at h
  grind

theorem Late.mul {a b : F} (ha : 0 < a) (hb : 0 < b) (eq : v.val b = g + v.val a) :
    Late v g (fun x => b ≤ x*a) := by
  have n := Preorder.ne_of_gt ha
  have k := Lean.Grind.Field.IsOrdered.inv_pos_iff.mpr ha
  refine ⟨b*a⁻¹,⟨OrderedRing.mul_pos hb k,?_⟩,?_⟩
  · rw [v.mul (Preorder.ne_of_gt hb) (Preorder.ne_of_gt k),inv_value n,eq]
    grind
  · intro x _ l
    have := OrderedRing.mul_le_mul_of_nonneg_right l (Preorder.le_of_lt ha)
    rwa [Semiring.mul_assoc,Lean.Grind.Field.inv_mul_cancel n,Semiring.mul_one] at this

end EH26.Valued
