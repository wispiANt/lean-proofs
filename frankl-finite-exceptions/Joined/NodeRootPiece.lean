module

public import Joined.NodeCappedPassing
public import Joined.NodeOrder
public import Joined.NodeParentRoom

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_root_piece {m N n b r : ℕ} (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n)
    (I F : Row n) (c : Fin n → ℝ) (K g L M q J : ℕ) (h₀ δ ε P : ℝ) (D : Family n)
    (hin : univ.map σ ⊆ I) (hout : Disjoint (univ.map τ ∪ F) I)
    (hfree : Disjoint (univ.map σ ∪ univ.map τ) F) (hc : NodeScore I c) (hD : Shifted D)
    (hrows : 5*b ≤ 3*r) (hLM : L ≤ M) (hMK : 8*M ≤ K) (hMg : 8*M ≤ g)
    (hI : r*K ≤ m) (hO : 4*(r*g) ≤ 5*N) (hf : 4*F.card ≤ b*g)
    (π : OrderPair m N) (p : AdjacentRankCap) (coin : Bool) (x : ℤ) :
    let A := nodeOrder σ τ I c K g L M q J h₀ δ ε P D
    let X := chainBlock (π.1.toEmbedding.trans σ) (π.2.toEmbedding.trans τ) 0 0 (b*K) (b*g-F.card) x
    A.lo b < x → x ≤ artificialCappedBlock A F b p coin π 0 0 →
    0 ≤ ((b*K:ℕ):ℤ)+x ∧ 0 ≤ ((b*g-F.card:ℕ):ℤ)-x ∧
      b*(K-M) < ((X ∪ F) ∩ I).card ∧ (((X ∪ F) ∩ I).card:ℤ) = ((b*K:ℕ):ℤ)+x ∧
      nodePass I c K g L M q J h₀ δ ε P D b (X ∪ F) := by
  intro A X hx hp
  have hsep : ∀ x ∈ univ.map σ, ∀ y ∈ univ.map τ, x < y :=
    fun x hx y hy => hc.1 x (hin hx) y
      (fun h => disjoint_left.mp hout (mem_union_left _ hy) h)
  have hfit (z : ℤ) (hz : z ∈ Icc (A.lo b) (A.hi b)) :=
    node_parent_room hrows hLM hMK hMg hI hO hf z
      (by rw [← neg_mul];exact (mem_Icc.mp hz).1) (mem_Icc.mp hz).2
  have hu := hp.trans (artificial_capped_block_bounds A F b p coin π 0 0).2
  have h := hfit x (mem_Icc.mpr ⟨hx.le,hu⟩)
  obtain ⟨_,hcnt,hpass⟩ := node_capped_passing A I F hin hout hfree hsep
    (node_order_valid σ τ I c K g L M q J h₀ δ ε P D hc hD) b 0 0
    (show M ≤ K by omega) (show F.card ≤ b*g by omega) (fun _ h => Or.inl h)
    π p coin hfit x hx.le hp
  refine ⟨h.1,h.2.2.1,?_,hcnt,hpass⟩
  have he : ((b*(K-M):ℕ):ℤ) = ((b*K:ℕ):ℤ)+A.lo b := by
    unfold ArtificialOrder.lo A nodeOrder
    rw [Nat.cast_mul,Nat.cast_sub (by omega : M ≤ K)];push_cast;ring
  change (((X ∪ F) ∩ I).card:ℤ) = ((b*K:ℕ):ℤ)+x at hcnt
  omega

end Window.Pairs
