/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- Modified for this edition. Kept the acyclicity criterion and added the unfolding equivalence.

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public section

namespace SimpleGraph

theorem isAcyclic_iff_forall_not_isCycle {V : Type*} {G : SimpleGraph V} :
    G.IsAcyclic ↔ ∀ ⦃v : V⦄ (c : G.Walk v v), ¬c.IsCycle := Iff.rfl

/-- **A height criterion for acyclicity.** If `f` is a height function on the vertices such that
every vertex has at most one neighbour whose height is at most its own, then the graph is
acyclic: on a cycle, a vertex of greatest height would have two distinct such neighbours. -/
theorem isAcyclic_of_forall_adj_le_eq {V α : Type*} [LinearOrder α]
    {G : SimpleGraph V} (f : V → α)
    (h : ∀ ⦃v u w : V⦄, G.Adj v u → G.Adj v w → f u ≤ f v → f w ≤ f v → u = w) :
    G.IsAcyclic := by
  classical
  rw [SimpleGraph.isAcyclic_iff_forall_not_isCycle]
  intro v c hc
  -- Rotate the cycle so that it starts at a vertex `w` of greatest height.
  obtain ⟨w, hw, hmax⟩ := c.support.toFinset.exists_max_image f ⟨v, by simp⟩
  rw [List.mem_toFinset] at hw
  have hc' := hc.rotate hw
  have hle : ∀ i, f ((c.rotate w hw).getVert i) ≤ f w := fun i =>
    hmax _ (List.mem_toFinset.mpr ((c.mem_support_rotate_iff w hw).mp
      ((c.rotate w hw).getVert_mem_support i)))
  -- Its second and penultimate vertices are distinct neighbours of `w` of height at most `f w`.
  exact hc'.snd_ne_penultimate <| h ((c.rotate w hw).adj_snd hc'.not_nil)
    ((c.rotate w hw).adj_penultimate hc'.not_nil).symm (hle _) (hle _)

end SimpleGraph
