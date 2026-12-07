module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace Diamond6

open Finset
open scoped BigOperators

abbrev Link := Fin 6 → Fin 6 → Bool

/-- The degree of a labelled link vertex. -/
def linkDegree (L : Link) (v : Fin 6) : ℕ := (univ.filter fun w => L v w = true).card

/-- The link contribution to the conflict count: each unordered link edge is counted once. -/
def innerPairs (L : Link) (v : Fin 6) : Finset (Fin 6 × Fin 6) :=
  univ.filter fun p => p.1 < p.2 ∧ L p.1 p.2 = true ∧ p.1 ≠ v ∧ p.2 ≠ v ∧
    (L v p.1 = true ∨ L v p.2 = true)

def linkNeighbours (L : Link) (v : Fin 6) : Finset (Fin 6) :=
  univ.filter fun w => L v w = true

def ceiling (L : Link) (v : Fin 6) : ℕ :=
  (innerPairs L v).card + ∑ w ∈ linkNeighbours L v, min (5 - linkDegree L v) (5 - linkDegree L w)

/-- Index the 15 unordered vertex pairs by columns of the strict upper triangle. -/
def linkBit (i j : Fin 6) : ℕ :=
  let (a, b) := (min i.val j.val, max i.val j.val)
  b * (b - 1) / 2 + a

def maskLink (m : ℕ) : Link := fun i j => if i = j then false else m.testBit (linkBit i j)

/-- The four link complements `2C₃`, `C₆`, `2P₃`, `3P₂` in this order.
The first and third use triples `012`, `345`; the centre of each path comes first. -/
def modelLink (k : Fin 4) : Link := fun i j =>
  i != j && !(match k.val with
    | 0 => i.val / 3 == j.val / 3
    | 1 => ((i.val + 1) % 6 == j.val) || ((j.val + 1) % 6 == i.val)
    | 2 => (i.val / 3 == j.val / 3) && (i.val % 3 == 0 || j.val % 3 == 0)
    | _ => i.val / 2 == j.val / 2)

/-- The necessary badness test, applied to the ceilings rather than the actual counts. -/
def countTest (q : Fin 6 → ℕ) : Prop :=
  (∀ v, 11 ≤ q v) ∨ 5 ≤ (univ.filter fun v => 12 ≤ q v).card

def ceilingTest (L : Link) : Prop := countTest (ceiling L)

instance (L : Link) : Decidable (ceilingTest L) := by unfold ceilingTest countTest; infer_instance

theorem countTest_mono {f g : Fin 6 → ℕ} (hle : ∀ i, f i ≤ g i) (h : countTest f) : countTest g := by
  rcases h with h | h
  · exact Or.inl fun i => (h i).trans (hle i)
  · refine Or.inr (h.trans (card_le_card ?_))
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2.trans (hle i)⟩

/-- Test a particular relabelling, rather than searching over all permutations in Lean. -/
def ReLabels (L : Link) (k : Fin 4) (p : Fin 6 → Fin 6) : Prop :=
  Function.Injective p ∧ ∀ i j, L i j = modelLink k (p i) (p j)

instance (L : Link) (k : Fin 4) (p : Fin 6 → Fin 6) : Decidable (ReLabels L k p) := by
  unfold ReLabels Function.Injective
  infer_instance

end Diamond6
