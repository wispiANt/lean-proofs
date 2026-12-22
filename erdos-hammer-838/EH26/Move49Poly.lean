module

public import EH26.Move49Field

/-! A polynomial at Y transfers with its coefficients. Finitely many
such values can be held fixed by fixing finitely many index positions. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Move49
open Std Trajectory Gap45 Min47 Cell48 Cells.Fiber Field47
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
variable {C F : Type} [Lean.Grind.Field F] [LT F] [LE F] [LawfulOrderLT F]
  [IsLinearOrder F] [Lean.Grind.OrderedRing F]
  {r : World C F} {vs : List F} {σ : Auto r.color} {p q : Index → Prop}
open Basis49

omit [LE F] [LawfulOrderLT F] [IsLinearOrder F] [Lean.Grind.OrderedRing F] in
theorem coordinate {x : F} (h : x ∈ vs) : Link r vs σ x x := by
  obtain ⟨i,m⟩ := List.getElem?_of_mem h
  simpa [Term.eval,env,m] using (Link.term (r:=r) (vs:=vs) (σ:=σ) [] (.var 0 0 i))

theorem polyMove (good : Good r vs) (cut : ∀ i, p i → q (σ.toFun i))
    {x : F} (h : Basis49.Poly (cutField r p) vs x) :
    ∃ y, Basis49.Poly (cutField r q) vs y ∧ Link r vs σ x y := by
  induction h with
  | const a =>
    obtain ⟨y,k,l⟩ := fieldMove good cut a
    exact ⟨y,.const k,l⟩
  | var a => exact ⟨_,.var a,coordinate a⟩
  | add _ _ a b =>
    obtain ⟨_,u,i⟩ := a
    obtain ⟨_,v,j⟩ := b
    exact ⟨_,.add u v,i.add j⟩
  | mul _ _ a b =>
    obtain ⟨_,u,i⟩ := a
    obtain ⟨_,v,j⟩ := b
    exact ⟨_,.mul u v,i.mul j⟩

theorem held {x : F} (h : Basis49.Poly (cutField r p) vs x) :
    ∃ l : List Index, ∀ σ : Auto r.color, (∀ i ∈ l, σ.toFun i = i) → Link r vs σ x x := by
  induction h with
  | const a =>
    obtain ⟨l,g,u⟩ := named a vs
    refine ⟨l,fun σ f => ⟨l,g,u,?_⟩⟩
    rw [show l.map σ.toFun = l by simpa using (List.map_congr_left (g:=id) f)]
    exact u
  | var a => exact ⟨[],fun _ _ => coordinate a⟩
  | add _ _ a b =>
    obtain ⟨l,i⟩ := a
    obtain ⟨t,j⟩ := b
    exact ⟨l++t,fun σ h => (i σ (fun x m => h x (List.mem_append_left _ m))).add
      (j σ (fun x m => h x (List.mem_append_right _ m)))⟩
  | mul _ _ a b =>
    obtain ⟨l,i⟩ := a
    obtain ⟨t,j⟩ := b
    exact ⟨l++t,fun σ h => (i σ (fun x m => h x (List.mem_append_left _ m))).mul
      (j σ (fun x m => h x (List.mem_append_right _ m)))⟩

theorem heldList (γ : List F) (h : ∀ x ∈ γ, Basis49.Poly (cutField r p) vs x) :
    ∃ l : List Index, ∀ σ : Auto r.color, (∀ i ∈ l, σ.toFun i = i) →
      ∀ x ∈ γ, Link r vs σ x x := by
  induction γ with
  | nil => exact ⟨[],by simp⟩
  | cons x xs ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp h
    obtain ⟨l,i⟩ := held a
    obtain ⟨t,j⟩ := ih b
    exact ⟨l++t,fun σ f => List.forall_mem_cons.mpr
      ⟨i σ (fun x m => f x (List.mem_append_left _ m)),j σ (fun x m => f x (List.mem_append_right _ m))⟩⟩
end EH26.Frame.Move49
