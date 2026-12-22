module

public import EH26.Bind51
public import EH26.Move51Body

/-! The packed witness is available coordinate by coordinate after
reindexing under an arbitrary finite vector of scalar quantifiers. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Move51
open Std Trajectory Gap45 Min47 Cell48 Cells Place49 Sweep49 Option50 Cert50 Scheme50
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
attribute [local instance] Model.field Model.le Model.lt Model.law Model.linear Model.ordered
variable {A B F : Type} [DecidableEq B] [Lean.Grind.Field F] [LT F] [LE F]
  [LawfulOrderLT F] [IsLinearOrder F] [Lean.Grind.OrderedRing F]
  {s : Schedule A} {l : Round A B} {c : Index → B} {v : Index → Tape F}
  {iv : P.IVT F} {J : Window} {deg : Nat} {P : Placed s l c v iv J deg}

open Local51

variable {K Y : Type} [Lean.Grind.Field K] [LT K] [LE K] [LawfulOrderLT K]
  [IsLinearOrder K] [Lean.Grind.OrderedRing K] {a : Params K} {G : Y → Env K}
  {w : Y → Fin (count P) → K}

theorem z_fn (hw : ∀ j, Fn a G (fun y => w y j)) (k : Nat) :
    Fn a G (fun y => z P (w y) k) := by
  by_cases h : k < l.width
  · simp only [z,dif_pos h]
    exact hw _
  simp only [z,dif_neg h]
  exact Fn.zero

theorem out_tuple (hw : ∀ j, Fn a G (fun y => w y j)) (b : B) :
    Tuple a G (fun y => out P (w y) b) P.N.vs.length := by
  refine ⟨fun _ => out_length P _ b,?_⟩
  intro k
  by_cases h : k < P.N.vs.length
  · simp only [out,List.getElem?_ofFn,dif_pos h,Option.getD_some]
    exact hw _
  simp only [out,List.getElem?_ofFn,dif_neg h,Option.getD_none]
  exact Fn.zero

end EH26.Frame.Move51
