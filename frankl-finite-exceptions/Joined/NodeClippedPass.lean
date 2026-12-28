module

public import Joined.NodeOrder
public import Joined.Tree.ClippedBottom

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_clipped_pass {n b : ℕ} (I : Row n) (c : Fin n → ℝ) (K g L M q J : ℕ)
    (h₀ δ ε P : ℝ) (D : Family n) (X : Row n) (hb : b < q)
    (hc : X.card = b*(K+g)) (hi : b*(K-M) ≤ (X ∩ I).card)
    (hp : nodePass I c K g L M q J h₀ δ ε P D b X) :
    clippedPartition (modifiedRows I c K h₀ δ ε P D) I b (K+g) (K-M) (K+L) X := by
  rcases hp with h|h
  · have he := h.antisymm hi
    have hs : (X \ I).card = b*(K+g-(K-M)) := by
      rw [card_sdiff,inter_comm I X,he,hc,Nat.mul_sub b (K+g)]
    have ht := clipped_partition_bottom (d := K+g) (high := K+L) (modifiedRows I c K h₀ δ ε P D) I (X ∩ I)
      (X \ I) inter_subset_right sdiff_disjoint he hs (by omega) (by omega)
    rwa [show X ∩ I ∪ (X \ I) = X by ext x; simp] at ht
  · simpa only [ite_eq_left hb] using h

end Window.Pairs
