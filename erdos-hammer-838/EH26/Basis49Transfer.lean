module

public import EH26.Basis49Order
public import EH26.Basis49Tracks

/-! Final step in a forced cell. Once the finitely
many selected values agree, every polynomial agrees in sign and
natural value. Coefficients can include any element of the cut field. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Basis49
open Lean.Grind Std Cells Cells.Fiber Natural
variable {F : Type} [Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F]
  [OrderedRing F] {A : F → Prop} {Y γ : List F} {x y : F}

open EH26.Sweep.Scalar.Field.Uni
variable {X : List F} {bs : List (Band F)}

omit [LE F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F] in
theorem Forced.order (h : Forced A X Y) : OrderedRel (Tracks A X Y) :=
  ⟨.const h.zero,.const h.one,.const h.negOne,Tracks.add,Tracks.mul,h.lt⟩

/-- Equal values on a list persist under repeated use of its entries. -/
theorem weights_map (g : F → F) {l : List F} (s : l ⊆ γ)
    (same : ∀ i ∈ γ, val i = val (g i)) :
    weights idFn [] (l.map g) = weights idFn [] l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change val (g i) + weights idFn [] (l.map g) = val i + weights idFn [] l
    rw [← same i (s List.mem_cons_self),ih (fun _ m => s (.tail _ m))]

def Fixed (A : F → Prop) (X Y γ : List F) :=
  ∀ i ∈ γ, ∃ j, Tracks A X Y i j ∧ val i = val j

theorem Span.transfer (span : Span A γ x) (good : ∀ i ∈ γ, i ≠ 0)
    (h : Forced A X Y) (same : Fixed A X Y γ) (r : Tracks A X Y x y) (n : x ≠ 0) :
    val x = val y := by
  classical
  obtain ⟨k,a,c,b,sa,sc,hb,nb,eq⟩ := span
  let g : F → F := fun i => if m : i ∈ γ then (same i m).choose else i
  have step (i : F) (m : i ∈ γ) : Tracks A X Y i (g i) ∧ val i = val (g i) := by
    simp only [g,dif_pos m]
    exact (same i m).choose_spec
  have ok (i : F) (m : i ∈ γ) := And.intro (good i m) (step i m).1
  have fix (i : F) (m : i ∈ γ) := (step i m).2
  have d := (h.order.row g r (.const hb) n nb
    (fun i m => ok i (sa m)) (fun i m => ok i (sc m))).mp eq
  rw [weights_map g sa fix,weights_map g sc fix] at d
  have e := (AddCommGroup.add_right_inj _ _ _).mp (eq.trans d.symm)
  rcases LinearOrder.trichotomy (val x) (val y) with lt|t|gt
  · exact False.elim (Preorder.ne_of_lt ((Linear.scale_lt k).mpr lt) e)
  · exact t
  exact False.elim (Preorder.ne_of_lt ((Linear.scale_lt k).mpr gt) e.symm)

theorem Basis.transfer (basis : Basis A X γ) (h : Forced A X Y)
    (same : Fixed A X Y γ) (r : Tracks A X Y x y) :
    sg x = sg y ∧ val x = val y := by
  refine ⟨h.order.sign r,?_⟩
  by_cases n : x = 0
  · rw [(h.order.eq r h.order.zero).mp n,n]
  exact (basis.span _ (r.poly h.zero) n).transfer (fun i m => (basis.good i m).2) h same r n

end EH26.Frame.Basis49
