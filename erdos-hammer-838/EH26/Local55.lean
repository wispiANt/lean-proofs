module

public import EH26.Body55

@[expose] public section
noncomputable section
namespace EH26.Frame.Response55
open Std Trajectory Gap45 Min47 Cell48 Cells Place49 Sweep49 Natural
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
open Cert50 Linear Sweep51 Option50 Sweep50 Rank54 Dispatch55
open Valued.Indexed hiding Index Source
open scoped Classical
attribute [local instance] Model.field Model.le Model.lt Model.law Model.linear Model.ordered
variable {A B F : Type} [DecidableEq B] [Lean.Grind.Field F] [LT F] [LE F]
  [LawfulOrderLT F] [IsLinearOrder F] [Lean.Grind.OrderedRing F]
  {s : Schedule A} {l : Round A B} {c : Index → B} {v : Index → Tape F}
  {iv : P.IVT F} {J : Window} {deg : Nat} {P : Placed s l c v iv J deg}
  {D : Ready P} (w : Witnesses D) (ps : Polys P)
local notation "K" => w.U.Power P.N.F
local notation "d" => P.N.vs.length
local notation "M" => Sweep51.scheme w ps
local notation "ν" => Natural.value K
variable (a : Entries (Group (w.U.Power P.N.F)))
local notation "E" => Cert50.Scheme.store M l.back a

theorem local_iff {t : Atoms B} (ok : Correct w ps a t) :
    Rank54.Local M l.back w.lifted E (program w ps a t) := by
  intro xs inc i pred n bound z legal
  let ρ := Valued.Indexed.stack (n+1) z (fun _ => i)
  have now : ρ (n+1) = i := by simp [ρ,Valued.Indexed.stack]
  have prev : (if !pred then (none : Option Index) else
      some (atRank l.back xs (ρ (if pred then 0 else n+1)))) =
      previous l.back xs pred z := by cases pred <;> simp [previous,ρ,Valued.Indexed.stack]
  have hs : ((List.range n).map fun j => atRank l.back xs (ρ (j+1))) =
      protect l.back xs n z := by
    apply List.map_congr_left
    intro j hj
    simp [ρ,Valued.Indexed.stack,List.mem_range.mp hj]
  change (program w ps a t pred n).holds ν (worldAt w ps a xs)
    (guards (Profile50.colors D ∘ xs.get)) ρ ↔ _
  rw [program,universal_iff]
  have eq (y : List K) (len : y.length = d) := incoming w ps a xs
    (ρ (if pred then 0 else n+1)) (!pred) y len
  simp only [Dispatch55.implies_iff,Valued.Indexed.Source.holds,List.map_cons,List.map_nil]
  have e (y : List K) (len : y.length = d) := eq y len
  constructor
  · intro h y cell q
    have r := (response_iff w ps a ok xs ρ n y cell.1
      ((answered w ps [] a).cells _ _ cell)).mp (h y cell.1 ((e y cell.1).mpr (by rw [prev]; exact ⟨cell,q⟩)))
    rwa [now,hs] at r
  · intro h y len m
    have k := (e y len).mp m
    rw [prev] at k
    obtain ⟨cell,q⟩ := k
    apply (response_iff w ps a ok xs ρ n y len ((answered w ps [] a).cells _ _ cell)).mpr
    rw [now,hs]
    exact h y cell q

end EH26.Frame.Response55
