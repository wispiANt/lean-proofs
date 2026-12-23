module

public import DomaticStars.Domatic
public import DomaticStars.Tree

@[expose] public section

/-! # The sufficiency half of Conjecture 3 -/

namespace DomaticStars
open Filter

universe u

variable {W : Type*} [Fintype W]

/-- The class of `H`-free graphs is DOM-bounded, with a binding function that tends to infinity. -/
theorem exists_tendsto_bound_of_tree (H : SimpleGraph W) (hH : H.IsTree) (hdiam : H.diam ≤ 3) :
    ∃ f : ℕ → ℕ, (∀ d, 0 < f d) ∧ Tendsto f atTop atTop ∧
      ∀ (V : Type u) [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj],
        InducedFree H G → f G.minDegree ≤ domaticNumber G := by
  have : Nonempty W := hH.connected.nonempty
  obtain ⟨e⟩ := exists_embedding_doubleStar hH hdiam
  set r := Fintype.card W
  refine ⟨fun d => max 1 ⌊(d : ℝ) / (32 * Real.log d + 4 * r + 60)⌋₊,
    fun d => lt_of_lt_of_le one_pos (le_max_left _ _),
    tendsto_atTop_mono (fun d => le_max_right _ _) (tendsto_bound r), ?_⟩
  intro V _ _ G _ hfree
  refine max_le (one_le_domaticNumber G) ?_
  rcases Nat.eq_zero_or_pos G.minDegree with h0 | hpos
  · simp [h0]
  · exact floor_le_domaticNumber G Fintype.card_pos ⟨fun g => hfree.false (g.comp e)⟩ hpos

theorem domBounded_of_tree (H : SimpleGraph W) (hH : H.IsTree) (hdiam : H.diam ≤ 3) :
    DOMBounded.{u} fun _ G => InducedFree H G := by
  obtain ⟨f, h1, h2, h3⟩ := exists_tendsto_bound_of_tree.{u} H hH hdiam
  exact ⟨f, h1, fun m => (h2.eventually_gt_atTop m).exists, h3⟩

end DomaticStars
