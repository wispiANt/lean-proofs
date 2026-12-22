module

public import EH25.GeoHull

/-!
The planar minimum of the cup count times the cap count. Configurations
are horizontally ordered, and we use the all-triples chain convention
already used in the generator budget of EH25.Geo.Cutting.
-/

@[expose] public section
namespace EH26.Geo
open Erdos838 Erdos838.Geometry EH25.Geo.Cutting

def Ordered (xs : List Point) := xs.Pairwise (fun p q => p.x < q.x)

structure Valid (xs : List Point) : Prop where
  order : Ordered xs
  general : ∀ a ∈ xs, ∀ b ∈ xs, ∀ c ∈ xs, a.x < b.x → b.x < c.x →
    slope a b ≠ slope b c

def subsets {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs => subsets xs ++ (subsets xs).map (x :: ·)

open Classical in
noncomputable def chains (xs : List Point) (d : Dir) :=
  (subsets xs).filter (fun ys => decide (ys ≠ [] ∧ Homogeneous ys d))

noncomputable def count (xs : List Point) (d : Dir) := (chains xs d).length
noncomputable def cost (xs : List Point) := count xs .cup * count xs .cap

def Realized (n k : Nat) := ∃ xs, Valid xs ∧ xs.length = n ∧ cost xs = k

open Classical in
noncomputable def g (n : Nat) : Nat :=
  if h : ∃ k, Realized n k ∧ ∀ j, Realized n j → k ≤ j then h.choose else 0

/-- Bit-length normalization. At n = 0,1 the value is irrelevant to the cuts. -/
noncomputable def scale (n : Nat) : Rat := ((g n).log2 : Rat) / (n.log2 : Rat)^2

/-- Rational strict tests with a fixed positive margin along a cofinal subsequence. -/
def cuts (a : Nat → Rat) : Core.Tests :=
  ⟨fun z => ∃ w : Rat, z < w ∧ ∀ N, ∃ n ≥ N, w ≤ a n,
   fun z => ∃ w : Rat, w < z ∧ ∀ N, ∃ n ≥ N, a n ≤ w⟩

noncomputable def tests := cuts scale
noncomputable def dyadic := cuts (fun d => scale (2^d))

end EH26.Geo
