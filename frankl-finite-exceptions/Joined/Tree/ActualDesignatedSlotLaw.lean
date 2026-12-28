module

public import Joined.Tree.ActualMarkedNodeBudget

@[expose] public section

open Finset Window WindowMerge LastTools
open scoped BigOperators Pointwise

namespace WindowTree

/-- A cyclic node's designated label set is precisely the image of
its fixed slot set under the same outside designation permutation. -/
theorem designated_forest_node_realized {N n slots : ℕ} (label : Fin slots ↪ Fin N)
    (ρ : Equiv.Perm (Fin N)) (τ : Fin N ↪ Fin n) (t s : MergeShape) (j : ℕ) (v : MergeShape) :
    designatedForestNode (realizedRepeatEmbedding label ρ τ) t s j v =
      (ρ • designatedForestNode label t s j v).map τ := by
  rw [← image_smul]
  change designatedForestNode (label.trans (ρ.toEmbedding.trans τ)) t s j v =
    ((designatedForestNode label t s j v).image (ρ.toEmbedding : Fin N → Fin N)).map τ
  rw [designated_forest_node_map,← map_map]
  exact congrArg (Finset.map τ) (map_eq_image _ _)

/-- The non-root marked node has the exact weighted slot law and
all the required rooms for the finite repair estimate. -/
theorem actual_designated_slot_room {m N slots r K g t u z : ℕ}
    (A M : Row m) (hM : M ⊆ A) (label : Fin slots ↪ Fin N) (marks : ℕ)
    (t₁ s₁ v : MergeShape) (pos : ℕ) (hfit : designatedForestFits t₁ s₁ pos v)
    (hI : m = r*K+t) (hO : N+t+u = r*g) (hA : A.card+z = t) (hR : slots+z = t+u)
    (hN : 19*(r*g) ≤ 20*N) (hpart : t₁.rows+s₁.rows = r) (hr : 0 < r)
    (hg : 20 ≤ g) (ht : 5*t₁.rows ≤ 3*r) (hs : 5*s₁.rows ≤ 3*r)
    (hb : 5*v.rows ≤ 3*r) (L : ℕ) (hL : 20*L ≤ g) :
    let B := univ.map label
    let T := designatedMarkedSlots label marks
    let R := designatedForestNode label t₁ s₁ pos v
    M ⊆ A ∧ T ⊆ B ∧ R ⊆ B ∧ R.card ≤ v.rows*g ∧
      v.rows*(K-L) ≤ m-A.card ∧ v.rows*(g+L)-R.card ≤ N-B.card := by
  intro B T R
  have hrep : 20*slots ≤ r*g := by omega
  obtain ⟨_,_,h₁,h₂⟩ := designated_top_group_room hr hg hrep hpart ht hs
  obtain ⟨hsub,hcap⟩ := designated_forest_node_geometry label t₁ s₁ g pos v hfit h₁ h₂
  have hB : B.card = slots := by simp [B]
  obtain ⟨hI',hO'⟩ := designated_nonroot_pool_room hI hO hA hR hN hL hb
  change R ⊆ B at hsub
  change 4*R.card ≤ v.rows*g at hcap
  exact ⟨hM,map_subset_map.mpr (filter_subset _ _),hsub,by omega,hI',by rw [hB]; omega⟩

end WindowTree
