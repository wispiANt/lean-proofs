module

public import EH26.Move49Span
public import EH26.Place49Auto

/-! One list of polynomial values for all nonprincipal cuts in a common
open range. The room to the right of the first cut avoids every support
position of the chosen tuple. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Move49
open Std Trajectory Gap45 Min47 Cell48 Cells.Fiber Field47
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
variable {C F : Type} [Lean.Grind.Field F] [LT F] [LE F] [LawfulOrderLT F]
  [IsLinearOrder F] [Lean.Grind.OrderedRing F]
  {r : World C F} {vs : List F} {σ : Auto r.color} {p q : Index → Prop}
open Basis49 Place49
variable {γ : List F}

theorem polyIncl (sub : ∀ i, p i → q i) {x : F} (h : Basis49.Poly (cutField r p) vs x) :
    Basis49.Poly (cutField r q) vs x := by
  induction h with
  | const a => exact .const (nested (data r) sub _ a)
  | var a => exact .var a
  | add _ _ a b => exact .add a b
  | mul _ _ a b => exact .mul a b

theorem uniform (marks : List Index) (g : Good r vs) (gp : Gap p) (h : Basis (cutField r p) vs γ) :
    ∃ J : Window, (∀ i, p i → i < J.a) ∧
      (∀ i ∈ marks, p i ∨ J.b < i) ∧ ∀ q, Gap q → Within q J → Basis (cutField r q) vs γ := by
  obtain ⟨l,fix⟩ := heldList γ (p:=p) (r:=r) (vs:=vs) (fun x m => (h.good x m).1)
  obtain ⟨J,early,avoid⟩ := afterGap gp (l++marks)
  refine ⟨J,early,fun i m => avoid i (List.mem_append_right _ m),fun q gq w => ?_⟩
  have sub (i) (m : p i) : q i := w.1 i (le_of_lt (early i m))
  have keep (i) (m : i ∈ l) : p i ↔ q i := by
    refine ⟨sub i,fun a => ?_⟩
    exact (avoid i (List.mem_append_left _ m)).resolve_right (fun t => Lean.Grind.Preorder.lt_irrefl _ (Lean.Grind.Preorder.lt_trans t (w.2 i a)))
  obtain ⟨σ,pt,e⟩ := mapGap g.paint gp gq l keep
  have rev (i) (m : q i) : p ((back σ).toFun i) :=
    (e _).mpr (by change q (σ.toFun (σ.inv i)); rwa [σ.right])
  have stable := fix σ pt
  have nonzero (x) (m : x ∈ γ) := (h.good x m).2
  refine ⟨fun x m => ⟨polyIncl sub (h.good x m).1,nonzero x m⟩,
    indepMove g rev stable nonzero h.indep,?_⟩
  intro y a nz
  obtain ⟨x,b,t⟩ := polyMove g rev a
  have nx := t.nz g nz
  exact spanMove g (fun i => (e i).mp) stable nonzero t.flip nx (h.span _ b nx)

end EH26.Frame.Move49
