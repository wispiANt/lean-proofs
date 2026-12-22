module

public import EH26.Accept74
public import EH26.Extraction75
public import EH26.Menu76
public import EH26.Race76
public import EH26.Witness75

/-! The terminal signs of the constructed answer. Exact recovery computes the
earlier observations on the retained tape. That tape is an increasing
reindexing of the original winning tape, followed by embeddings of ordered
fields, so the recovered sign rows are the rows of the original profile.
For a compiled game this proves the terminal hypothesis `FromProfile`. -/

@[expose] public section
set_option maxHeartbeats 4000000
set_option Elab.async false
noncomputable section
namespace EH26.Frame.Terminal77
open Std Trajectory Gap45 Min47 Cell48 Cells Place49 Sweep49 Natural
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
attribute [local instance] Model.field Model.le Model.lt Model.law Model.linear Model.ordered
open Cert50 Linear Sweep51 Option50 Sweep50 Lead52 Cert64 Round53

section transport
variable {F : Type} [Lean.Grind.Field F] [LT F] [LE F]
  [LawfulOrderLT F] [IsLinearOrder F] [Lean.Grind.OrderedRing F]

/-- The sign row of a tape on one tuple. -/
def row (T : Tests) (v : Index → Tape F) (xs : List Index) : List Field.Sign :=
  (termsAt T xs.length).map (Valued.Menu.signs (read (xs.map v)))

theorem actual_row (T : Tests) (v : Index → Tape F) (xs : List Index) :
    (actual T v xs).map Prod.fst = row T v xs := by
  simp only [actual,row,termsAt,List.map_map]
  rfl

theorem row_map {K : Type} [Lean.Grind.Field K] [LT K] [LE K] [LawfulOrderLT K]
    [IsLinearOrder K] [Lean.Grind.OrderedRing K] (f : Map F K)
    (T : Tests) (v : Index → Tape F) (xs : List Index) :
    row T (copyTape f ∘ v) xs = row T v xs := by
  rw [← actual_row,← actual_row,actual_map]
  simp only [remap,List.map_map]
  rfl

omit [LE F] [LawfulOrderLT F] [IsLinearOrder F] [Lean.Grind.OrderedRing F] in
theorem row_reindex (T : Tests) (v : Index → Tape F) (ix : Index → Index) (xs : List Index) :
    row T (v ∘ ix) xs = row T v (xs.map ix) := by
  simp only [row,List.map_map,List.length_map]

/-- Coherence alone makes the sign row a function of the colors. -/
theorem row_colors {B : Type} {s : Schedule B} {E : EndTest B} {c : Index → B}
    {v : Index → Tape F} (h : Profile s E c v) (T : Tests) {xs ys : List Index}
    (x : Increasing xs) (y : Increasing ys) (e : xs.map c = ys.map c) :
    row T v xs = row T v ys := by
  let S := {zs : List Index // Increasing zs ∧ zs.map c = xs.map c}
  have unif : Uniform (fun z : S => read (z.val.map v)) := fun i j =>
    h.indiscernible i.2.1 j.2.1 (i.2.2.trans j.2.2.symm)
  have k := Valued.signs_eq unif ⟨xs,x,rfl⟩ ⟨ys,y,e.symm⟩
  have len : xs.length = ys.length := by simpa only [List.length_map] using congrArg List.length e
  simp only [row,len]
  exact List.map_congr_left fun t _ => congrFun k t

end transport

section compiled
open EH26.Round72.Assembly Wire72 Tag75 Witness75
open Geo.Words.Game.Translate Geo.Words.Game.Translate.Script EH25.Opt

/-- The constant embedding into an ultrapower over any index type. -/
def constant {J F : Type} [Lean.Grind.Field F] [LT F] (U : Ultra J) : Map F (U.Power F) where
  map x := U.pack (fun _ => x)
  int _ := rfl
  add _ _ := rfl
  mul _ _ := rfl
  lt _ _ := U.const _
  eq _ _ := Ultra.pack_eq.trans (U.const _)

/-- A profile over the first power realizes its own sign table in the field
used by the terminal check. Only the constant embedding is applied. -/
theorem realized {u : Family} {B : Type} (m : Machine u B) (t : OptionTable u) (T : Tests)
    {U : Ultra Trajectory.Trials} {c : Index → B} {v : Index → Tape (U.Power R)}
    (dense : Index.painted c) (h : Profile m.schedule (m.Test t) c v)
    {σ : List B → List Field.Sign}
    (rows : ∀ xs, Increasing xs → σ (xs.map c) = row T v xs) : Realized m t T σ := by
  refine ⟨U,c,copyTape (constant U) ∘ v,dense,h.diagonal U,fun xs inc => ?_⟩
  exact (row_map (constant U) T v xs).trans (rows xs inc).symm

end compiled

end EH26.Frame.Terminal77
