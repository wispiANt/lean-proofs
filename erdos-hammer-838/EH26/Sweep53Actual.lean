module

public import EH26.Sweep53Cells

/-! The graphs from the auxiliary profile meet
the word requirements on the actual lifted tape, in either direction. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Sweep53
open Std Trajectory Gap45 Min47 Cell48 Cells Place49 Sweep49 Natural
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
open Cert50 Linear Sweep51 Option50 Sweep50
attribute [local instance] Model.field Model.le Model.lt Model.law Model.linear Model.ordered
variable {A B F : Type} [Lean.Grind.Field F] [LT F] [LE F]
  [LawfulOrderLT F] [IsLinearOrder F] [Lean.Grind.OrderedRing F]
  {s : Schedule A} {l : Round A B} {c : Index → B} {v : Index → Tape F}
  {iv : P.IVT F} {J : Window} {deg : Nat}

theorem fine_game {T : EndTest B} (win : Unbounded (.play s l) R T) :
    ∃ c : Index → B, Index.painted c ∧ ∃ U : Ultra Trajectory.Trials,
    Trajectory.Fine U ∧ Nonzero (Group (U.Power R)) ∧
    ∃ _iv : EH26.Sweep.Scalar.Field.Uni.P.IVT (U.Power R),
    ∃ v : Index → Tape (U.Power R), Profile (.play s l) T c v := by
  obtain ⟨c,h⟩ := Index.colored (.play s l)
  obtain ⟨U,t⟩ := Ultra.fine (Trajectory.Task Index)
  exact ⟨c,h,U,t,unlimited U (Fine.tall t),U.ivt R.ivt,Fine.first t win c⟩

variable [DecidableEq B] {P : Placed s l c v iv J deg}
  {D : Ready P} (w : Witnesses D)

def specs : Specs where
  width := (fixedCodes w).length
  dimension := P.N.vs.length
  basis := (Profile50.coeffs D).attach.map w.auxiliary.basis
  matrix := (List.finRange P.m).map w.auxiliary.matrix
  cell := w.auxiliary.cell

def source : Word53.Source B := (specs w).source

theorem physical_eq (i : Index) :
    read [w.lifted i] =
      Profile50.physical D w.samples.positions (diagonal w.U) (direction l.back i) := by
  rw [Profile50.physical,Profile50.involution]
  exact read_map (diagonal w.U) [_]

theorem site_valid (i : Index) :
    (specs w).regular (read [w.lifted i]) ∧
      test (specs w).intersection (read [w.lifted i]) (P.N.vs.map (diagonal w.U).map) := by
  rw [physical_eq]
  obtain ⟨bs,h⟩ := Profile50.Auxiliary.cells D w.samples.positions
    (diagonal w.U) w.auxiliary w.ivK
  let a := direction l.back i
  have hit (b : Bool) := (h b a).1.2.2 _ (List.length_map (f:=(diagonal w.U).map))
  refine ⟨⟨?_,?_⟩,(hit true).mp (h true a).2.1,(hit false).mp (h false a).2.1⟩
  · intro p m
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp m
    exact ⟨_,(h true a).2.2.1 u⟩
  intro b
  refine ⟨_,(h b a).1,fun ys mem => ?_⟩
  obtain ⟨_,t,g,_⟩ := (h b a).2.2.2 ys mem
  intro p m
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp m
  exact ⟨t u,g u⟩

theorem valid (xs : List Index) : (specs w).valid w.lifted xs :=
  ⟨fun _ _ => shared_lifted w _ _,fun _ => (site_valid w _).1,
    fun _ => ⟨P.N.vs.map (diagonal w.U).map,List.length_map _,fun _ => (site_valid w _).2⟩⟩

theorem holds (a : Entries (Group (w.U.Power P.N.F))) (xs : List Index) :
    Word53.holds (source w) (Profile50.colors D) w.lifted a xs :=
  ((specs w).source_iff _ _ _ _).mpr (valid w xs)

end EH26.Frame.Sweep53
