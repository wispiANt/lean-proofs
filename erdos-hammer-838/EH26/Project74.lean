module

public import EH26.Round62

/-! The program compiled by the reader is the program which the
strategy satisfies. The transition programs are equal. The two pair tests
differ, and the semantic one implies the one read from syntax. -/

@[expose] public section
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
noncomputable section
namespace EH26.Frame.Project74
open Std Trajectory Gap45 Min47 Cell48 Cells Place49 Sweep49 Natural
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
open Cert50 Linear Sweep51 Option50 Sweep50 Seed48 Rank54 Dispatch55
open Valued.Indexed hiding Index Source
open scoped Classical
attribute [local instance] Model.field Model.le Model.lt Model.law Model.linear Model.ordered
variable {A B F : Type} [DecidableEq B] [Lean.Grind.Field F] [LT F] [LE F]
  [LawfulOrderLT F] [IsLinearOrder F] [Lean.Grind.OrderedRing F]
  {s : Schedule A} {l : Round A B} {c : Index → B} {v : Index → Tape F}
  {iv : P.IVT F} {J : Window} {deg : Nat} {P : Placed s l c v iv J deg}
  {D : Ready P} (w : Witnesses D) (ps : Polys P)
  {a : Entries (Group (w.U.Power P.N.F))} {m : Nat} (tab : Coeff55.Table w ps a m)
  (T : Tests) (slots : Slots B) (rules : Rules B)
local notation "C" => Syntax60.project w ps tab T slots rules
local notation "M" => Sweep51.scheme w ps

theorem size_eq : (M).q.length = (C).size := by
  change (qValues D ps (diagonal w.U)).length = _
  simp [qValues,Option50.slots,Syntax60.project,Syntax60.Cert.size]

theorem offset_eq : Slots55.offset M a m = (C).offset := by
  unfold Slots55.offset Syntax60.Cert.offset
  rw [size_eq w ps tab T slots rules]
  rfl

theorem alt_eq (x y : B) : Slots55.alt M a m x y = (C).alt x y := by
  unfold Slots55.alt Syntax60.Cert.alt Cert50.Scheme.widths
  rw [offset_eq w ps tab T slots rules,size_eq w ps tab T slots rules]
  rfl

theorem atoms_eq : Response55.atoms w ps a m = Response62.atoms C := by
  unfold Response55.atoms Response62.atoms
  simp only [offset_eq w ps tab T slots rules,alt_eq w ps tab T slots rules]
  rfl

theorem transitions_eq :
    Response55.transitions w ps a m = Response62.transitions C := by
  unfold Response55.transitions Response62.transitions Response55.move
  rw [atoms_eq w ps tab T slots rules]
  rfl

theorem joint_eq :
    Start61.joint C (Sweep53.specs w).width (C).recipe.oldCommon =
      Joint54.source w ps a.common.length := by
  unfold Start61.joint
  rw [Start61.project_specs]
  rfl

theorem pair_holds (g : Entries (Group (w.U.Power P.N.F))) (xs : List Index) :
    Word53.holds (Response62.source C) (Profile50.colors D) w.lifted g xs :=
  Support62.projected_source w ps tab T slots rules (Natural.value (w.U.Power P.N.F))
    _ _ g xs (Support56.holds w g xs)

/-- The compiled program is true on every word of the stored actual data. -/
theorem compiled (size : ∀ i, (a.site i).length = m) (nz : Nonzero (Group F))
    (bounded : (M).Bounded (Natural.value (w.U.Power P.N.F))) :
    let E := Round62.compile C (Sweep53.specs w).width
    Checked E.tests (Profile50.colors D) w.lifted ((M).store l.back a)
      (Rank54.word E.tests E.program) := by
  intro E
  have law := Sweep53.laws w nz
  apply (Combined55.checked_iff law _ _ _ _ _).mpr
  constructor
  · intro xs _
    apply (Word53.word_iff law _ _ _ _ xs).mpr
    rw [joint_eq,Joint54.both]
    exact ⟨(Word53.word_iff law _ _ _ _ _).mp (Joint54.checked w ps nz a xs (by assumption)),
      pair_holds w ps tab T slots rules _ xs⟩
  · rw [← transitions_eq]
    exact (Response55.bounded w ps a size nz _ (List.Subset.refl _)).mpr bounded

end EH26.Frame.Project74
