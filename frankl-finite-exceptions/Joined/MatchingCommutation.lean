module

public import Joined.CanonicalMatching
public import Joined.SliceMatchingDirichlet

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

private theorem disjoint_swaps_commute {n : ℕ} (e f : DistinctLabelPair n)
    (h : Disjoint ({e.val.1,e.val.2} : Row n) {f.val.1,f.val.2}) (x : Fin n) :
    Equiv.swap e.val.1 e.val.2 (Equiv.swap f.val.1 f.val.2 x) =
      Equiv.swap f.val.1 f.val.2 (Equiv.swap e.val.1 e.val.2 x) := by
  have hDis (a b : Fin n) (ha : a ∈ ({e.val.1,e.val.2} : Row n))
      (hb : b ∈ ({f.val.1,f.val.2} : Row n)) : a ≠ b := by
    intro he
    exact disjoint_left.mp h (he ▸ ha) hb
  have h₁ := hDis _ _ (mem_insert_self _ _) (mem_insert_self _ _)
  have h₂ := hDis _ _ (mem_insert_self _ _) (mem_insert_of_mem (mem_singleton_self _))
  have h₃ := hDis _ _ (mem_insert_of_mem (mem_singleton_self _)) (mem_insert_self _ _)
  have h₄ := hDis _ _ (mem_insert_of_mem (mem_singleton_self _)) (mem_insert_of_mem (mem_singleton_self _))
  by_cases hx₁ : x = e.val.1
  · subst x
    rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂,Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne h₃ h₄]
  by_cases hx₂ : x = e.val.2
  · subst x
    rw [Equiv.swap_apply_of_ne_of_ne h₃ h₄,Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne h₁ h₂]
  by_cases hx₃ : x = f.val.1
  · subst x
    rw [Equiv.swap_apply_of_ne_of_ne h₁.symm h₃.symm,Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne h₂.symm h₄.symm]
  by_cases hx₄ : x = f.val.2
  · subst x
    rw [Equiv.swap_apply_of_ne_of_ne h₂.symm h₄.symm,Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne h₁.symm h₃.symm]
  simp only [Equiv.swap_apply_of_ne_of_ne hx₁ hx₂,Equiv.swap_apply_of_ne_of_ne hx₃ hx₄]

theorem consecutive_matching_swaps_commute (n : ℕ) (π : Equiv.Perm (Fin n)) :
    ((consecutiveMatching n π).map (fun e => Equiv.swap e.val.1 e.val.2)).Pairwise
      (fun τ σ => ∀ x, τ (σ x) = σ (τ x)) :=
  List.Pairwise.map _ disjoint_swaps_commute (consecutive_matching_pairwise n π)

theorem consecutive_matching_slice_swaps_commute {n k : ℕ} (π : Equiv.Perm (Fin n)) :
    ((consecutiveMatching n π).map (fun e =>
      relabelSlice (n := n) (k := k) (Equiv.swap e.val.1 e.val.2))).Pairwise
      (fun τ σ => ∀ X, τ (σ X) = σ (τ X)) := by
  refine List.Pairwise.map _ (fun e f h X => ?_) (consecutive_matching_pairwise n π)
  apply Subtype.ext
  change (X.val.map (Equiv.swap f.val.1 f.val.2).toEmbedding).map
    (Equiv.swap e.val.1 e.val.2).toEmbedding =
    (X.val.map (Equiv.swap e.val.1 e.val.2).toEmbedding).map
      (Equiv.swap f.val.1 f.val.2).toEmbedding
  rw [map_map,map_map]
  congr 1
  exact Function.Embedding.ext (disjoint_swaps_commute e f h)

theorem slice_transposition_involutive {n k : ℕ} (x y : Fin n) :
    Function.Involutive (relabelSlice (n := n) (k := k) (Equiv.swap x y)) := by
  intro X
  apply Subtype.ext
  change (X.val.map (Equiv.swap x y).toEmbedding).map (Equiv.swap x y).toEmbedding = X.val
  rw [map_map,show (Equiv.swap x y).toEmbedding.trans (Equiv.swap x y).toEmbedding =
      Function.Embedding.refl (Fin n) from Function.Embedding.ext (Equiv.swap_apply_self x y),map_refl]

end WindowRanks
