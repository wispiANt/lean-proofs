module

public import Mathlib.Tactic
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Data.ZMod.Units
public import Mathlib.Data.List.Cycle
public import Mathlib.Data.List.NodupEquivFin
public import Mathlib.Data.List.Permutation
public import Mathlib.Data.List.Intervals
public import Mathlib.Algebra.BigOperators.Group.List.Lemmas

@[expose] public section

/-!
# Alspach: the public definitions, verbatim

These three definitions are copied character for character from the reviewed public statement,
so the API below is proved about exactly the objects the public statement uses.
-/

namespace Alspach

open SimpleGraph

variable {V : Type*} [DecidableEq V]

/-- The edges of the closed walk through `l`: `l[i] l[i+1]` and `l[last] l[0]`. -/
def cycleEdges (l : List V) : List (Sym2 V) :=
  (l.zip (l.rotate 1)).map (fun p => s(p.1, p.2))

/-- `l` lists the vertices of a cycle: at least three of them, all distinct. -/
def IsCycleList (l : List V) : Prop :=
  l.Nodup ∧ 3 ≤ l.length

/-- `cs` is a decomposition of `G` into cycles: every listed cycle is a cycle of `G`, and every
edge of `G` lies in exactly one listed cycle. The length of cycle `c` is `c.length`. -/
def IsCycleDecomp (G : SimpleGraph V) (cs : List (List V)) : Prop :=
  (∀ c ∈ cs, IsCycleList c ∧ ∀ e ∈ cycleEdges c, e ∈ G.edgeSet) ∧
  ∀ e ∈ G.edgeSet, (cs.flatMap cycleEdges).count e = 1

end Alspach
