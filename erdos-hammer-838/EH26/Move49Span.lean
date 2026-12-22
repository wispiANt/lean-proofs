module

public import EH26.Basis49Order
public import EH26.Move49Poly

/-! Transport integer relations by bounds on products in the field. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Move49
open Std Trajectory Gap45 Min47 Cell48 Cells.Fiber Field47
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
variable {C F : Type} [Lean.Grind.Field F] [LT F] [LE F] [LawfulOrderLT F]
  [IsLinearOrder F] [Lean.Grind.OrderedRing F]
  {r : World C F} {vs : List F} {σ : Auto r.color} {p q : Index → Prop}
open Basis49
variable {γ : List F}

omit [LE F] [LawfulOrderLT F] [IsLinearOrder F] [Lean.Grind.OrderedRing F] in
theorem ordered (g : Good r vs) (σ : Auto r.color) : OrderedRel (Link r vs σ) := by
  refine ⟨Link.zero,?_,?_,Link.add,Link.mul,fun a b => (Link.compare g a b).2⟩
  · simpa [ops,Lean.Grind.Ring.intCast_one] using Link.int (r:=r) (vs:=vs) (σ:=σ) 1
  · simpa [ops,Lean.Grind.Ring.intCast_neg,Lean.Grind.Ring.intCast_one] using
      Link.int (r:=r) (vs:=vs) (σ:=σ) (-1)

theorem spanMove (g : Good r vs) (e : ∀ i, p i → q (σ.toFun i))
    (stable : ∀ a ∈ γ, Link r vs σ a a) (nz : ∀ a ∈ γ, a ≠ 0)
    {x y : F} (l : Link r vs σ x y) (nx : x ≠ 0) (h : Span (cutField r p) γ x) :
    Span (cutField r q) γ y := by
  obtain ⟨k,a,c,b,u,v,m,n,t⟩ := h
  obtain ⟨z,hz,s⟩ := fieldMove g e m
  refine ⟨k,a,c,z,u,v,hz,s.nz g n,?_⟩
  simpa only [List.map_id] using ((ordered g σ).row (a:=a) (c:=c) (k:=k) id l s nx n
    (fun i j => ⟨nz i (u j),stable i (u j)⟩) (fun i j => ⟨nz i (v j),stable i (v j)⟩)).mp t

theorem indepMove (g : Good r vs) (e : ∀ i, q i → p ((back σ).toFun i))
    (stable : ∀ a ∈ γ, Link r vs σ a a) (nz : ∀ a ∈ γ, a ≠ 0)
    (h : Indep (cutField r p) γ) : Indep (cutField r q) γ := by
  induction γ with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp stable
    obtain ⟨u,v⟩ := List.forall_mem_cons.mp nz
    rw [Indep] at h ⊢
    exact ⟨fun k => h.1 (spanMove g e (fun i m => (b i m).flip) v a.flip u k),ih b v h.2⟩
end EH26.Frame.Move49
