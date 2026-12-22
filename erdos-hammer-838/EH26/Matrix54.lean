module

public import EH26.Matrix54Core

/-! At every point of both cells choose one named matrix
tuple, test all colors and check all supplied coefficient signs.
The list of polynomials need not depend on the selected word. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Matrix54
open Std Trajectory Gap45 Min47 Cell48 Cells Place49 Sweep49 Seed48
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
open Natural Option50 Sweep50
attribute [local instance] Model.field Model.le Model.lt Model.law Model.linear Model.ordered
variable {A B F : Type} [DecidableEq B] [Lean.Grind.Field F] [LT F] [LE F]
  [LawfulOrderLT F] [IsLinearOrder F] [Lean.Grind.OrderedRing F]
  {s : Schedule A} {l : Round A B} {c : Index → B} {v : Index → Tape F}
  {iv : P.IVT F} {J : Window} {deg : Nat} {P : Placed s l c v iv J deg}
  {D : Ready P} (w : Witnesses D)
variable {K : Type} [Lean.Grind.Field K] [LT K]
variable [LE K] [LawfulOrderLT K] [IsLinearOrder K] [Lean.Grind.OrderedRing K]

open Cert50

def site (ps : Polys P) : Sentence :=
  Sentence.all [true,false] fun init => Cell48.all P.N.vs.length
    (.neg (.both (w.auxiliary.cell init) (.neg (someTuple P.m (body w ps)))))

def Valid (ps : Polys P) (e : Env K) :=
  ∀ init ys, ys.length = P.N.vs.length → test (w.auxiliary.cell init) e ys →
    ∃ t, Good w ps e ys t

theorem site_iff (ps : Polys P) (e : Env K) :
    (site w ps).holds (ops K) e ↔ Valid w ps e := by
  rw [site,Sentence.all_iff]
  constructor
  · intro h init ys len mem
    have k := (Cell48.all_iff _ _ e).mp (h init (by cases init <;> simp)) ys len
    obtain ⟨t,p⟩ := (tuple_iff P.m (body w ps) (binders e ys)).mp
      (Classical.byContradiction fun no => k ⟨mem,no⟩)
    exact ⟨t,(body_iff w ps e ys len t).mp p⟩
  intro h init _
  apply (Cell48.all_iff _ _ e).mpr
  intro ys len bad
  obtain ⟨t,p⟩ := h init ys len bad.1
  exact bad.2 ((tuple_iff _ _ _).mpr ⟨t,(body_iff w ps e ys len t).mpr p⟩)

def source (ps : Polys P) : Word53.Source B := .atom () [0] (.pure (site w ps))

theorem source_iff (ps : Polys P) (c' : Index → B) (v' : Index → Tape K)
    (a : Entries (Group K)) (xs : List Index) :
    Word53.holds (source w ps) c' v' a xs ↔
      ∀ i : Fin xs.length, Valid w ps (read [v' (xs.get i)]) :=
  forall_congr' fun i => site_iff w ps (read [v' (xs.get i)])

theorem valid (ps : Polys P) (i : Index) : Valid w ps (read [w.lifted i]) := by
  rw [Sweep53.physical_eq]
  obtain ⟨bs,h⟩ := Profile50.Auxiliary.cells D w.samples.positions
    (diagonal w.U) w.auxiliary w.ivK
  intro init ys len mem
  have u := h init (direction l.back i)
  have dec := (u.2.2.2 ys ((u.1.2.2 _ len).mpr mem)).1
  exact ⟨_,good_actual w ps _ _ ys len dec⟩

theorem holds (ps : Polys P) (a : Entries (Group (w.U.Power P.N.F))) (xs : List Index) :
    Word53.holds (source w ps) (Profile50.colors D) w.lifted a xs :=
  (source_iff w ps _ _ _ _).mpr (fun _ => valid w ps _)

end EH26.Frame.Matrix54
