module

public import DirectedLD

public section

/-!
# Proved solution

Comparator checks that each declaration below has exactly the statement of its counterpart in
`Challenge.lean` and uses only the permitted axioms. The proofs are in the `DirectedLD` library:
`bound` and `bound_source_free` in `DirectedLD/Main.lean`, `isolated_props` and
`isolated_lower` in `DirectedLD/Examples.lean`.
-/

namespace DirectedLD

/-- **Two-thirds bound, corrected by sources.** Every finite twin-free digraph of order `n` with
`s` sources has a locating-dominating set `T` with `3 |T| ≤ 2n + s`. -/
theorem two_thirds {V : Type*} [Fintype V] (L : V → Set V)
    (loopless : ∀ v, v ∉ L v)
    (open_inj : Function.Injective L)
    (closed_inj : Function.Injective (fun v => insert v (L v))) :
    ∃ T : Finset V,
      (∀ v ∉ T, ∃ u ∈ T, u ∈ L v) ∧
      (∀ v ∉ T, ∀ w ∉ T,
        L v ∩ (T : Set V) = L w ∩ (T : Set V) → v = w) ∧
      3 * T.card ≤ 2 * Fintype.card V + ({v : V | L v = ∅} : Set V).ncard :=
  bound L loopless open_inj closed_inj

/-- **Two-thirds bound without sources.** Every finite twin-free digraph of order `n` in which
every vertex has an in-neighbour has a locating-dominating set `T` with `3 |T| ≤ 2n`. -/
theorem two_thirds_source_free {V : Type*} [Fintype V] (L : V → Set V)
    (loopless : ∀ v, v ∉ L v)
    (open_inj : Function.Injective L)
    (closed_inj : Function.Injective (fun v => insert v (L v)))
    (free : ∀ v, (L v).Nonempty) :
    ∃ T : Finset V,
      (∀ v ∉ T, ∃ u ∈ T, u ∈ L v) ∧
      (∀ v ∉ T, ∀ w ∉ T,
        L v ∩ (T : Set V) = L w ∩ (T : Set V) → v = w) ∧
      3 * T.card ≤ 2 * Fintype.card V :=
  bound_source_free L loopless open_inj closed_inj free

/-- The four-vertex example is loopless and twin-free, and vertex `3` is a source. -/
theorem isolated_hyp :
    (∀ v, v ∉ isolated v) ∧ Function.Injective isolated ∧
    Function.Injective (fun v => insert v (isolated v)) ∧ isolated 3 = ∅ :=
  isolated_props

/-- **Source obstruction.** In the four-vertex example every dominating set `T` (so every
locating-dominating set) has `3 |T| > 2n`: the bound `2n/3` fails for twin-free digraphs with a
source, so the correction by the number of sources is needed. -/
theorem source_obstruction (T : Finset (Fin 4))
    (dom : ∀ v ∉ T, ∃ u ∈ T, u ∈ isolated v) :
    2 * Fintype.card (Fin 4) < 3 * T.card :=
  isolated_lower T dom

end DirectedLD
