module

public import EH26.Address80
public import EH26.Chain81

/-! The pivot comparison of a packet which reads the stored entries of an
answered pass. The pass checks pairs of words at the slots of its computed
address table. The comparison is then read on the forms of the packet. -/

@[expose] public section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
noncomputable section
namespace EH26.Frame.Pivot83
open Std Trajectory Linear Cert50 Entries75 Side75 Transfer75 Place49 Natural
open EH25.SweepOnline (orient orient_map orient_twice)
open Sweep.Scalar Sweep.Scalar.Field.Uni
open Pass62 (inv)
open Erdos838.Group (Word)

theorem map_split {X : Type} (f : Nat → X) {n p : Nat} (h : p < n) :
    (List.range n).map f = (List.range p).map f ++ f p :: (List.range' (p+1) (n-(p+1))).map f := by
  rw [Sampled59.range_split h,List.map_append,List.map_cons]

theorem orient_range {X : Type} (back : Bool) (f : Nat → X) (n : Nat) :
    orient back ((List.range n).map f) = (List.range n).map fun i => f (Pass62.pos back n i) := by
  cases back
  · simp [orient,Pass62.pos]
  · apply List.ext_getElem
    · simp [orient]
    · intro i hi hj
      simp [orient,Pass62.pos,List.getElem_reverse]

theorem cut_at {B : Type} [DecidableEq B] (ds : List B) (b : B) (h : b ∈ ds) :
    ds = ds.take (ds.idxOf b) ++ b :: ds.drop (ds.idxOf b + 1) := by
  have lt := List.idxOf_lt_length_of_mem h
  have e : ds[ds.idxOf b] = b := by
    have := Word53.lookup h
    rwa [List.getElem?_eq_getElem lt,Option.some.injEq] at this
  conv => lhs; rw [← List.take_append_drop (ds.idxOf b) ds,List.drop_eq_getElem_cons lt,e]

section reads
variable {A B F : Type} [DecidableEq B] [Lean.Grind.Field F] [LT F] [LE F]
  [LawfulOrderLT F] [IsLinearOrder F] [Lean.Grind.OrderedRing F]

/-- The pair test of a pass at the slots of its computed address table. The
number of nonzero new observations is a function of the colors. -/
def Ruled (C : Syntax60.Cert A B) (c : Index → B) (v : Index → Tape F) (a : Entries (Group F)) : Prop :=
  ∃ count : List B → Nat,
    (∀ xs, Increasing xs → (nonzero ((parts xs).flatMap (actual C.tests v))).length = count (xs.map c)) ∧
    ∀ xs ys, Increasing xs → Increasing ys →
      (Address80.address C (count ∘ orient C.l.back)).check C.l.prior C.l.back
        (selected C.tests c v a xs).report (selected C.tests c v a ys).report

variable {b : Nat} (C : Syntax60.Cert A B) (code : B → Fin b) (c : Index → B) (d : Divisible (Group F)) (K : List (Group F)) (V : Index → List (Group F))

variable {v : Index → Tape F} {a : Entries (Group F)}

/-! ### From traversal order to words -/

/-- The position of play rank i, in traversal order. -/
def seat (back : Bool) (n : Nat) (f : Nat → Index) (i : Nat) : Index := direction back (f (Pass62.pos back n i))

theorem pos_lt (back : Bool) {n i : Nat} (hi : i < n) : Pass62.pos back n i < n := by
  cases back <;> simp [Pass62.pos] <;> omega

theorem seat_turn (back : Bool) (n : Nat) (f : Nat → Index) :
    turn back ((List.range n).map f) = (List.range n).map (seat back n f) := by
  rw [turn,orient_range,List.map_map]
  rfl

theorem turn_seat (back : Bool) (n : Nat) (f : Nat → Index) :
    turn back ((List.range n).map (seat back n f)) = (List.range n).map f := by
  rw [← seat_turn,turn_twice]

end reads
end EH26.Frame.Pivot83
