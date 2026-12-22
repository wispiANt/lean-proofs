module

public import EH26.Finite75
public import EH26.Joint74
public import EH26.Record78
public import EH26.Transfer75

/-! The constructed packet of an answered stage. -/

@[expose] public section
set_option maxHeartbeats 4000000
set_option Elab.async false
noncomputable section
namespace EH26.Frame.Stage77
open Std Trajectory Gap45 Min47 Cell48 Cells Place49 Sweep49 Natural
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
attribute [local instance] Model.field Model.le Model.lt Model.law Model.linear Model.ordered
open Cert50 Linear Sweep51 Option50 Sweep50 Lead52 Cert64

section layout
variable {A B F : Type} [DecidableEq B] [Lean.Grind.Field F] [LT F] [LE F]
  [LawfulOrderLT F] [IsLinearOrder F] [Lean.Grind.OrderedRing F]
  {s : Schedule A} {l : Round A B} {c : Index → B} {v : Index → Tape F}
  {iv : P.IVT F} {J : Window} {deg : Nat} {P : Placed s l c v iv J deg}
  {D : Ready P} (w : Witnesses D) (a : Entries (Group (w.U.Power P.N.F))) (ps : Polys P)

theorem lenQ (i : Index) (b : B) :
    ((scheme w ps).optionQ i b).length = (scheme w ps).q.length := by
  change (qValues D ps (w.φ i b)).length = (qValues D ps (diagonal w.U)).length
  simp [qValues]

/-- The slots of the actual store are those of the generated menu. -/
theorem stored {m : Nat} (size : ∀ i, (a.site i).length = m) :
    Menu76.Stored (c:=Profile50.colors D) P.layout.dim l.new m (scheme w ps).q.length
      ((scheme w ps).store l.back a).site := by
  refine ⟨fun y => ?_⟩
  let i := direction l.back y
  refine ⟨a.site y,Cert50.vector ((scheme w ps).u i),(scheme w ps).block i,rfl,size y,?_,fun b => ?_⟩
  · simp only [Cert50.vector,List.length_map,List.length_finRange]
    rfl
  · simp only [Cert50.Scheme.block,Cert50.vector,List.length_append,List.length_map,
      List.length_finRange,lenQ]
    rfl

end layout

/-- The storage layout survives a thinner line and an embedding of groups. -/
theorem stored_moved {B G H : Type} [Lean.Grind.IntModule G] [Lean.Grind.IntModule H]
    {c : Index → B} {dim : B → Nat} {ds : List B} {ol np : Nat} {v : Index → List G}
    (h : Menu76.Stored (c:=c) dim ds ol np v) (ix : Index → Index) (f : G → H) (zero : f 0 = 0) :
    Menu76.Stored (c:=c ∘ ix) dim ds ol np (fun y => (v (ix y)).map f) := by
  refine ⟨fun y => ?_⟩
  obtain ⟨old,vec,blk,shape,ho,hv,hb⟩ := h.shape (ix y)
  refine ⟨old.map f,vec.map f,fun d => (blk d).map f,?_,by simp [ho],by simp [hv],
    fun d => by simp [hb]⟩
  rw [shape]
  simp only [List.map_append,List.map_flatMap,List.map_replicate,zero,Function.comp_apply]

theorem nonzero {F K : Type} [Lean.Grind.IntModule F] [LT F] [Lean.Grind.IntModule K] [LT K]
    (e : Hom F K) (nz : Nonzero F) : Nonzero K := by
  obtain ⟨x,h⟩ := nz
  have p := (e.lt 0 x).mp h
  rw [e.zero] at p
  exact ⟨_,p⟩

end EH26.Frame.Stage77
