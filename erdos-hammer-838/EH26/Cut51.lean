module

public import EH26.Matrix51Data

/-! All scalar constants for one transition are available
through the right endpoint of its own reserve block. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Cut51
open Std Trajectory Gap45 Min47 Cell48 Cells Place49 Sweep49
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
open Natural Option50
attribute [local instance] Model.field Model.le Model.lt Model.law Model.linear Model.ordered
variable {A B F : Type} [DecidableEq B] [Lean.Grind.Field F] [LT F] [LE F]
  [LawfulOrderLT F] [IsLinearOrder F] [Lean.Grind.OrderedRing F]
  {s : Schedule A} {l : Round A B} {T : EndTest B} {c : Index → B} {v : Index → Tape F}
  {iv : P.IVT F} {J : Window} {deg : Nat} {P : Placed s l c v iv J deg}
variable {K : Type} [Lean.Grind.Field K] [LT K] [LE K] [LawfulOrderLT K]
  [IsLinearOrder K] [Lean.Grind.OrderedRing K]
open Local51
open Field47 Lean.Grind.Preorder
variable (D : Ready P) (f : Map P.N.F K) (i : Index)

omit [DecidableEq B] in
theorem supported (r : World B K) (cut : Index → Prop) (s : Support)
    (h : ∀ i ∈ s.zs, cut i) (d i j : Nat) : cutField r cut (ctx r s d i j) := by
  let e := ctx r s
  have zero : cutField r cut 0 := by
    simpa [ops,Lean.Grind.Ring.intCast_zero] using! (closed (raw r.X r.Z r.base cut)).int 0
  change cutField r cut (e d i j)
  match d with
  | 0 | 1 | _+6 => exact zero
  | 2 => exact mem (.inl ⟨i,j,rfl⟩)
  | 3 | 4 =>
      simp only [e,ctx,Data.ctx,Data.rows]
      split
      · exact mem (.inr (.inl ⟨_,j,rfl⟩))
      · exact zero
  | 5 =>
      simp only [e,ctx,Data.ctx,Data.rows]
      split
      · rename_i a u
        exact mem (.inr (.inr ⟨a,h a (List.mem_of_getElem? u),j,rfl⟩))
      · exact zero

def params : Params K where
  ok := Cert50.available D f i
  zero := by
    refine ⟨0,?_,Review49.map_zero f⟩
    exact supported P.N.r _ ⟨[],[]⟩ (by simp) 0 0 0

omit [LE K] [LawfulOrderLT K] [IsLinearOrder K] [Lean.Grind.OrderedRing K] in
theorem data_ok : Matrix51.Data D f i (params D f i) := by
  let W := D.blocks.plan.block (some i)
  have early : (Review49.front D).b ≤ W.b :=
    le_trans (Review49.front_before D (some i)) (Std.le_of_lt W.lt)
  constructor
  · exact fun j k => ⟨_,mem (.inl ⟨j,k,rfl⟩),rfl⟩
  · exact fun x k => ⟨_,mem (.inr (.inl ⟨x,k,rfl⟩)),rfl⟩
  · intro b k
    exact ⟨_,mem (.inr (.inr ⟨_,le_trans (Std.le_of_lt (Review49.front_ref D b).2) early,k,rfl⟩)),rfl⟩
  · intro x hx
    refine ⟨x,Field47.nested (data P.N.r) ?_ x (D.V.coeff x hx),rfl⟩
    intro j hj
    exact le_trans (Std.le_of_lt (Lean.Grind.Preorder.lt_trans (D.V.early j hj) (Review49.front D).lt)) early
  · intro d j k
    refine ⟨_,supported P.N.r _ (D.blocks.support (some i)) ?_ d j k,rfl⟩
    exact fun a ha => Std.le_of_lt ((D.blocks.copy (some i)).localRows a
      (List.mem_append_right _ ha)).2

end EH26.Frame.Cut51
