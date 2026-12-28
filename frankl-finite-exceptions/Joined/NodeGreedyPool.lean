module

public import Joined.NodeCappedPassing
public import Joined.NodeGreedyRanks

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_greedy_pool {m N n a b r : ℕ} (A : ArtificialOrder m N n)
    (I R S : Row n) (hin : univ.map A.inside ⊆ I)
    (hout : Disjoint (univ.map A.outside ∪ (R∪S)) I)
    (hfree : Disjoint (univ.map A.inside ∪ univ.map A.outside) (R∪S))
    (hRS : Disjoint R S)
    (hsep : ∀ x ∈ univ.map A.inside, ∀ y ∈ univ.map A.outside, x < y)
    (hD : A.Valid) (hbot : ∀ b X, (X ∩ I).card ≤ b*(A.K-A.M) → A.test b X)
    (hrows : 5*(a+b) ≤ 3*r) (hLM : A.L ≤ A.M) (hMK : 8*A.M ≤ A.K) (hMg : 8*A.M ≤ A.g)
    (hI : r*A.K ≤ m) (hO : 4*(r*A.g) ≤ 5*N) (hrg : 8 ≤ r*A.g)
    (hR : 4*R.card ≤ a*A.g) (hS : 4*S.card ≤ b*A.g)
    (p t : AdjacentRankCap) (π : GreedyOrderPair m N) (z : ℤ)
    (hl : A.lo (a+b) ≤ z) (hg : z ≤ nodeGreedy A R S a b p t π) :
    let U := chainBlock (π.2.1.toEmbedding.trans A.inside) (π.2.2.toEmbedding.trans A.outside)
      0 0 ((a+b)*A.K) ((a+b)*A.g-(R∪S).card) z ∪ (R∪S)
    ((U ∩ I).card:ℤ) = (((a+b)*A.K:ℕ):ℤ)+z ∧ ∃ X Y : Row n,
      X ∪ Y = U ∧ Disjoint X Y ∧
      (X.card = a*(A.K+A.g) ∧ (X ∩ I).card ∈ Icc (a*(A.K-A.M)) (a*(A.K+A.L))) ∧
      (Y.card = b*(A.K+A.g) ∧ (Y ∩ I).card ∈ Icc (b*(A.K-A.M)) (b*(A.K+A.L))) ∧
      A.test a X ∧ A.test b Y := by
  intro U
  obtain ⟨i,j,hij,hi,hj⟩ := node_greedy_ranks A R S a b p t π z hl hg
  have hi' := mem_Icc.mpr ⟨hi.1,hi.2.trans (artificial_capped_block_bounds ..).2⟩
  have hj' := mem_Icc.mpr ⟨hj.1,hj.2.trans (artificial_capped_block_bounds ..).2⟩
  obtain ⟨f,_,g⟩ := artificial_capped_block_room A R S hrows hLM hMK hMg hI hO hrg hR hS
  let σ := π.2.1.toEmbedding.trans A.inside
  let τ := π.2.2.toEmbedding.trans A.outside
  let s := (((a*A.K:ℕ):ℤ)+i).toNat
  let u := (((a*A.g-R.card:ℕ):ℤ)-i).toNat
  let P := chainBlock σ τ 0 0 (a*A.K) (a*A.g-R.card) i
  let Q := chainBlock σ τ s u (b*A.K) (b*A.g-S.card) j
  obtain ⟨hx,hxi,hpx⟩ := node_capped_passing A I R hin
    (hout.mono_left (union_subset_union Subset.rfl subset_union_left)) (hfree.mono_right subset_union_left)
    hsep hD a 0 0 (by omega) (by omega) (hbot _) π.2 p π.1.1 f i hi.1 hi.2
  obtain ⟨hy,hyi,hpy⟩ := node_capped_passing A I S hin
    (hout.mono_left (union_subset_union Subset.rfl subset_union_right)) (hfree.mono_right subset_union_right)
    hsep hD b s u (by omega) (by omega) (hbot _) π.2 t π.1.2 (g i hi') j hj.1 hj.2
  have hσ : univ.map σ = univ.map A.inside := permuted_order_labels _ _
  have hτ : univ.map τ = univ.map A.outside := permuted_order_labels _ _
  have hd : Disjoint (univ.map σ) (univ.map τ) := by
    rw [hσ,hτ]
    exact (disjoint_union_left.mp hout).1.symm.mono_left hin
  have h₁ := f i hi'
  have h₂ := g i hi' j hj'
  obtain ⟨hpq,he⟩ := chainBlock_join σ τ hd (a*A.K) (a*A.g-R.card) (b*A.K) (b*A.g-S.card)
    i j h₁.1 h₁.2.2.1 h₂.1 h₂.2.2.1
  rw [← chainBlock_zero σ τ (a*A.K) (a*A.g-R.card) i] at hpq he
  have hsub : P ∪ Q ⊆ univ.map A.inside ∪ univ.map A.outside := by
    rw [← hσ,← hτ,show P ∪ Q = _ from he]
    exact union_subset_union (map_subset_map.mpr (subset_univ _)) (map_subset_map.mpr (subset_univ _))
  have hf := hfree.mono_left hsub
  have hd' : Disjoint (P ∪ R) (Q ∪ S) := by
    rw [disjoint_union_left,disjoint_union_right,disjoint_union_right]
    exact ⟨⟨hpq,hf.mono subset_union_left subset_union_right⟩,
      ⟨(hf.mono subset_union_right subset_union_left).symm,hRS⟩⟩
  have hu : (P ∪ R) ∪ (Q ∪ S) = U := by
    have ho : a*A.g-R.card+(b*A.g-S.card) = (a+b)*A.g-(R∪S).card := by
      rw [card_union_of_disjoint hRS,Nat.add_mul]
      omega
    rw [union_union_union_comm,show P ∪ Q = _ from he,ho,← Nat.add_mul,hij]
    unfold U
    rw [chainBlock_zero]
  refine ⟨?_,P ∪ R,Q ∪ S,hu,hd',hx,hy,hpx,hpy⟩
  rw [← hu,union_inter_distrib_right,card_union_of_disjoint (hd'.mono inter_subset_left inter_subset_left),
    Nat.cast_add,hxi,hyi,← hij,Nat.add_mul,Nat.cast_add]
  ring

end Window.Pairs
