module

public import EH26.Cert50Step
public import EH26.ValuedTables

/-! Field and group lookups on selections of positions. Common
group data precede the data at the listed positions, with repetitions. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Word53
open Std Lean.Grind Linear Natural Trajectory Cert50 Valued
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
open Valued.Indexed hiding Index Source
open scoped Classical
variable {F C : Type} [Lean.Grind.Field F] [LT F] [LE F] [LawfulOrderLT F]
  [IsLinearOrder F] [OrderedRing F]

abbrev Source (C : Type) := Indexed.Source Unit (List C → Prop)

def data (xs : List Index) (v : Index → Tape F) (a : Entries (Group F)) :
    Unit → List (Fin xs.length) → State F (Group F) :=
  fun _ is => (read ((is.map xs.get).map v),
    coordinate (a.common ++ (is.map xs.get).flatMap a.site))

def holds (p : Source C) (c : Index → C) (v : Index → Tape F) (a : Entries (Group F))
    (xs : List Index) :=
  ∀ i : Fin xs.length, p.holds (Natural.value F) (world (data xs v a))
    (fun g is => g (is.map (c ∘ xs.get))) (fun _ => i)

end EH26.Frame.Word53
