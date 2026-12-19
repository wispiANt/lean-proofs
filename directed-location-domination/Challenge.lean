module

public import Mathlib

@[expose] public section

/-!
# The two-thirds question of Foucaud, Heydarshahi and Parreau

F. Foucaud, S. Heydarshahi and A. Parreau, *Domination and location in twin-free digraphs*,
arXiv:1910.05311, §8 (Conclusion): does every twin-free digraph of order `n` admit a
locating-dominating set of size at most `2n/3`?

The paper's definitions, for a finite loopless digraph without multiple arcs on vertex set `V`, are
written with the open in-neighbourhood map `L : V → Set V`: `u ∈ L v` means there is an arc from
`u` to `v`, that is `L v = N⁻(v)`.

* loopless: no vertex is its own in-neighbour, `v ∉ L v`;
* a source is a vertex with no in-neighbours, `L v = ∅`;
* twin-free: no two distinct vertices have the same open in-neighbourhood `N⁻(v)` (open twins) or
  the same closed in-neighbourhood `N⁻[v] = N⁻(v) ∪ {v}` (closed twins); that is, both
  in-neighbourhood maps are injective;
* `T` is dominating: every vertex not in `T` has an in-neighbour in `T`;
* `T` is locating-dominating: it is dominating, and distinct vertices `v, w` outside `T` have
  distinct sets of in-neighbours in `T`; the statements use the contrapositive, equal traces
  `N⁻(v) ∩ T = N⁻(w) ∩ T` force `v = w`.

Sizes are compared in natural numbers (`3 |T| ≤ 2n` for `|T| ≤ 2n/3`), with
`n = Fintype.card V`. A source must lie in every dominating set, and the directed triangle plus an
isolated vertex (`isolated` below) has no dominating set of size at most `2n/3`; so the question
is answered with the bound `3 |T| ≤ 2n + s`, `s` the number of sources (at most one in a twin-free
digraph), which is `2n/3` for source-free digraphs.
-/

namespace DirectedLD

/-- For `n ≥ 3`, the directed triangle `0 → 1 → 2 → 0` on `Fin n`, with any remaining vertices isolated:
`u ∈ cycleRows v` means there is an arc from `u` to `v`. -/
def cycleRows {n : ℕ} (v : Fin n) : Set (Fin n) :=
  {u | u.val < 3 ∧ v.val = (u.val + 1) % 3}

/-- The directed triangle plus one isolated vertex `3`, a source. -/
def isolated := @cycleRows 4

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
      3 * T.card ≤ 2 * Fintype.card V + ({v : V | L v = ∅} : Set V).ncard := by
  sorry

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
      3 * T.card ≤ 2 * Fintype.card V := by
  sorry

/-- The four-vertex example is loopless and twin-free, and vertex `3` is a source. -/
theorem isolated_hyp :
    (∀ v, v ∉ isolated v) ∧ Function.Injective isolated ∧
    Function.Injective (fun v => insert v (isolated v)) ∧ isolated 3 = ∅ := by
  sorry

/-- **Source obstruction.** In the four-vertex example every dominating set `T` (so every
locating-dominating set) has `3 |T| > 2n`: the bound `2n/3` fails for twin-free digraphs with a
source, so the correction by the number of sources is needed. -/
theorem source_obstruction (T : Finset (Fin 4))
    (dom : ∀ v ∉ T, ∃ u ∈ T, u ∈ isolated v) :
    2 * Fintype.card (Fin 4) < 3 * T.card := by
  sorry

end DirectedLD
