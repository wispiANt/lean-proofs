module

public import West.Minimal
public import West.Reduction
import Mathlib.Tactic.Linarith

/-! # Saving on smaller odd instances, without a factor-criticality assumption -/

public section
namespace Papers.arxiv_2606_16921
open _root_.Papers.arxiv_2606_16921.Hypergraph

theorem IsMinimalWestCounterexample.smaller.{u} {V : Type u} [Finite V] {H : Hypergraph V}
    (hmin : IsMinimalWestCounterexample H) {W : Type u} [Finite W] (K : Hypergraph W)
    (hlt : Nat.card W < Nat.card V) (ho : Odd (Nat.card W))
    (hs : IsSpanning K) (hc : IsEdgeCovering K) (hr : HasMaxRankLe K 3)
    (hex : ∃ g, IsExactFracEdgeCover K g ∧ penalty K g < 1) :
    edgeCoverNum K ≤ (Nat.card W - 1) / 2 := by
  obtain ⟨g, hg, hp⟩ := hex
  have hw := weighted_of_smaller (V := W) (fun J hj hsj hcj hrj hfj hej ↦ by
    by_contra hn
    exact (Nat.lt_of_le_of_lt hj hlt).not_ge
      (hmin.2 J ⟨hsj, hcj, hrj, hfj, hej, hn⟩)) hr hs hc hg
  have hlt' : 2 * (edgeCoverNum K : ℝ) < (Nat.card W : ℝ) + 1 := by linarith
  have hh : 2 * edgeCoverNum K < Nat.card W + 1 := by exact_mod_cast hlt'
  obtain ⟨m, hm⟩ := ho
  omega

end Papers.arxiv_2606_16921
