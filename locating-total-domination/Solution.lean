module

public import FoucaudHenning

public section

/-!
# Proved solution

Comparator checks that the declaration below has exactly the statement of its counterpart in
`Challenge.lean` and uses only the permitted axioms. The proof is `FoucaudHenning.two_thirds` in
`FoucaudHenning.lean`.
-/

namespace FoucaudHenning

/-- **Conjecture 1 (Foucaud–Henning).** Every finite twin-free graph without isolated vertices has
a locating-total dominating set `D` with `3 |D| ≤ 2 |V|`. -/
theorem conjecture_1 {V : Type*} [Fintype V] (G : SimpleGraph V)
    (noIso : ∀ x, ∃ y, G.Adj x y)
    (openTwinFree : Function.Injective G.neighborSet)
    (closedTwinFree : Function.Injective (fun x => insert x (G.neighborSet x))) :
    ∃ D : Finset V, (∀ x, ∃ y ∈ D, G.Adj x y) ∧
      (∀ x ∉ D, ∀ y ∉ D, G.neighborSet x ∩ (D : Set V) =
        G.neighborSet y ∩ (D : Set V) → x = y) ∧
      3 * D.card ≤ 2 * Fintype.card V :=
  two_thirds G noIso openTwinFree closedTwinFree

end FoucaudHenning
