module

public import FK.Deletion
public import FK.Link
public import FK.Extend
public import FK.OneOutside
public import FK.Step

@[expose] public section

open Finset UniformEMC
namespace FK

variable {m k : ℕ}

def HMUpper (n k : ℕ) : Prop :=
  ∀ F : Finset (Finset (Fin n)), Admissible k F → F.card ≤ hmSize n k

/-- Deletion preserves the covering hypothesis. In the link, a cover by two
points forces the required loss by comparison with a deletion edge missing both. -/
theorem shifted_step (hk : 3 ≤ k) (hm : 3*k ≤ m)
    (del : HMUpper m k) (link : HMUpper m (k-1))
    {F : Finset (Finset (Fin (m+1)))} (h : Admissible k F) (hs : Shifted F) :
    F.card ≤ hmSize (m+1) k := by
  obtain ⟨G,D,hc,_,_,ud,nd,hg,hd⟩ := split_last (by omega) (by omega)
    h.uniform (EMC.noThreeDistinct h.noThree) hs
  have ag := h.deletion (by omega) hm hs hg
  rw [hc, hmSize_step hk hm]
  refine Nat.add_le_add (del G ag) ?_
  rcases extend_or_cover (by omega) (by omega) ud (EMC.noThree_of_uniform (by omega) ud nd)
    with ⟨L,hl,al⟩ | ⟨a,b,hab,cov⟩
  · exact (card_le_card hl).trans ((link L al).trans (hmSize_link_le hk hm))
  · obtain ⟨Y,hy,dy⟩ := ag.escape {a,b} (by simp [hab])
    have cy := ag.uniform Y hy
    have ha : a ∉ Y := fun ha => disjoint_left.mp dy ha (by simp)
    have hb : b ∉ Y := fun hb => disjoint_left.mp dy hb (by simp)
    have deficit := pairCovered (by omega) (by omega) ud hab ha hb cov (link_avoid h hm hs hg hd hy)
    rwa [cy, show k-1-1=k-2 by omega] at deficit

end FK
