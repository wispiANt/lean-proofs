module

public import EH26.Direct59
public import EH26.Group58
public import EH26.Physical58
public import EH26.Pivot58Symbols
public import EH26.Search58
public import EH26.Terminal57Fixed

/-! The comparison for the sampled template game, read from the
completeness pairs and slot addresses of Round55.Result. No menu,
symbol reading or finite pivot test is used. -/

@[expose] public section
set_option maxHeartbeats 2000000
noncomputable section
set_option linter.unusedSectionVars false
namespace EH26.Frame.Sampled59

open Game57
open Std Trajectory Gap45 Min47 Cell48 Cells Place49 Sweep49 Natural
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
open Cert50 Linear Sweep51 Option50 Sweep50 Seed48 Rank54
open Valued.Indexed hiding Index Source
open Matrix54 Matrix54Span Initial54 Support56 AtlasVisit56
open scoped Classical
attribute [local instance] Model.field Model.le Model.lt Model.law Model.linear Model.ordered
variable {A B F : Type} [DecidableEq B] [Lean.Grind.Field F] [LT F] [LE F]
  [LawfulOrderLT F] [IsLinearOrder F] [Lean.Grind.OrderedRing F]
  {s : Schedule A} {l : Round A B} {c : Index → B} {v : Index → Tape F}
  {iv : P.IVT F} {J : Window} {deg : Nat} {P : Placed s l c v iv J deg}
  {D : Ready P} (w : Witnesses D) (ps : Polys P)
  {a : Entries (Group (w.U.Power P.N.F))} {m : Nat} (tab : Coeff55.Table w ps a m)
  {I : Type} (U : Ultra I)

variable (base : Fin P.m → Scalar U)

open Erdos838.Sweep

open Dominance53


open EH25.SweepOnline (orient orient_map orient_twice)

theorem listAt_slots {G : Type} (u : Nat → G) (off : Nat) (qs : List G)
    (h : Initial54.atSlots u off qs) : listAt u off qs.length = qs := by
  apply List.ext_getElem (by simp [listAt])
  intro k hk hk'
  simp only [listAt,List.getElem_ofFn]
  exact (h ⟨k,hk'⟩).symm

theorem range_split {n i : Nat} (hi : i < n) :
    List.range n = List.range i ++ i :: List.range' (i+1) (n-(i+1)) := by
  obtain ⟨k,rfl⟩ : ∃ k, n = i + (k + 1) := ⟨n - (i+1), by omega⟩
  rw [List.range_eq_range',List.range_eq_range',← List.range'_append (s:=0) (m:=i) (n:=k+1) (step:=1)]
  simp [List.range'_succ]
  omega

end EH26.Frame.Sampled59
