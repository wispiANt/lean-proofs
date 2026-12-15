module

public import Mathlib
public import Rainbow

@[expose] public section

/-!
# Proved solution

Comparator checks that each theorem below has exactly the statement of its counterpart in
`Challenge.lean` and uses only the permitted axioms. The proofs combine the protected cut
`Rainbow.good_cut` (in `Rainbow/Cut.lean`) with `Rainbow.from_good` (in `Rainbow/Safety.lean`),
and `Rainbow.of_min_degree` in `Rainbow/Graph.lean`.

A colour on an unordered pair restricts to a colour on each edge. Adjacent
vertices already have a rainbow path of length one. For distinct nonadjacent
vertices, `TwoRainbow` supplies a common neighbour and different colours on the
two incident edges. Looplessness ensures that the three vertices are distinct.
-/

namespace Rainbow
universe u
variable {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Every nonedge has degree sum at least the order plus 1024. -/
theorem ore_surplus_1024
    (h : ∀ x y, x ≠ y → ¬G.Adj x y →
      Fintype.card V + 1024 ≤ G.degree x + G.degree y) :
    TwoRainbow G := by
  classical
  cases isEmpty_or_nonempty V with
  | inl hV => exact ⟨fun _ => false,fun x => isEmptyElim x⟩
  | inr hV =>
    obtain ⟨f,hf⟩ := good_cut G h
    exact from_good G h hf

/-- The minimum-degree hypothesis uses rational division, including for odd order. -/
theorem minimum_degree_surplus_512
    (h : (Fintype.card V : ℚ)/2 + 512 ≤ G.minDegree) :
    TwoRainbow G := by
  apply ore_surplus_1024
  apply of_min_degree G 512
  intro x
  have hx : (G.minDegree : ℚ) ≤ G.degree x := by exact_mod_cast G.minDegree_le_degree x
  have h' : (Fintype.card V : ℚ) + 2*512 ≤ 2*G.degree x := by linarith
  exact_mod_cast h'

/-- Conjecture 6.1, with a constant independent of both the order and the graph. -/
theorem conjecture_6_1 :
    ∃ C : ℕ, ∀ {W : Type u} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
      2 ≤ Fintype.card W → (Fintype.card W : ℚ)/2 + C ≤ H.minDegree → TwoRainbow H := by
  refine ⟨512,?_⟩
  intro W _ H _ _ h
  exact minimum_degree_surplus_512 H (by simpa using h)

end Rainbow
