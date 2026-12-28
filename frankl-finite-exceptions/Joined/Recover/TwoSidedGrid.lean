module

public import Joined.Recover.PrefixGrid

@[expose] public section

open Finset

namespace Window.Recover

/-- The grid on an interval is split at its reference width, so every
increment is sampled entirely in one local population. -/
def splitPrefixGrid (lo m hi g : ℕ) : Finset ℕ :=
  prefixGrid lo m g ∪ prefixGrid m hi g

def splitGridLength (m hi g j : ℕ) : ℕ :=
  if j < m then min g (m-j) else min g (hi-j)

theorem splitPrefixGrid_card (lo m hi g : ℕ) :
    (splitPrefixGrid lo m hi g).card ≤ (m-lo)/g+(hi-m)/g+4 := by
  have h := (card_union_le (prefixGrid lo m g) (prefixGrid m hi g)).trans
    (Nat.add_le_add (prefixGrid_card lo m g) (prefixGrid_card m hi g))
  unfold splitPrefixGrid
  omega

theorem splitPrefixGrid_subset_Icc {lo m hi g : ℕ} (hL : lo ≤ m) (hR : m ≤ hi) :
    splitPrefixGrid lo m hi g ⊆ Icc lo hi := by
  intro j hj
  rcases mem_union.mp hj with hj | hj
  · obtain ⟨h₁,h₂⟩ := mem_Icc.mp (prefixGrid_subset_Icc hL hj)
    exact mem_Icc.mpr ⟨h₁,h₂.trans hR⟩
  · obtain ⟨h₁,h₂⟩ := mem_Icc.mp (prefixGrid_subset_Icc hR hj)
    exact mem_Icc.mpr ⟨hL.trans h₁,h₂⟩

theorem splitPrefixGrid_cover {lo m hi g v : ℕ} (hL : lo ≤ m) (hR : m ≤ hi)
    (hg : 0 < g) (hlo : lo ≤ v) (hhi : v ≤ hi) :
    ∃ j ∈ splitPrefixGrid lo m hi g, j ≤ v ∧ v-j ≤ splitGridLength m hi g j := by
  by_cases hv : v < m
  · obtain ⟨j,hj,hv',h⟩ := prefixGrid_cover hg hlo hv.le
    have hjm : j < m := hv'.trans_lt hv
    exact ⟨j,mem_union_left _ hj,hv',by simpa only [splitGridLength,ite_eq_left hjm] using h⟩
  · obtain ⟨j,hj,hv',h⟩ := prefixGrid_cover hg (le_of_not_gt hv) hhi
    have hmj : m ≤ j := (mem_Icc.mp (prefixGrid_subset_Icc hR hj)).1
    exact ⟨j,mem_union_right _ hj,hv',by simpa only [splitGridLength,ite_eq_right (not_lt_of_ge hmj)] using h⟩

theorem splitGridLength_base (m hi g j : ℕ) :
    splitGridLength m hi g j ≤ g := by
  unfold splitGridLength
  split_ifs <;> exact min_le_left _ _

end Window.Recover
