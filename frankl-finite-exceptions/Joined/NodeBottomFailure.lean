module

public import Joined.NodeBlockCounts
public import Joined.NodeOrder
public import Joined.NodeParentRoom
public import Joined.NodeRawFailure

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_bottom_failure {m N n r b : ℕ}
    (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n) (I F : Row n)
    (c : Fin n → ℝ) (K g L M q J : ℕ) (h₀ δ ε P : ℝ) (D : Family n)
    (hin : univ.map σ ⊆ I) (hout : Disjoint (univ.map τ ∪ F) I)
    (hfree : Disjoint (univ.map τ) F)
    (hrows : 5*b ≤ 3*r) (hLM : L ≤ M) (hMK : 8*M ≤ K) (hMg : 8*M ≤ g)
    (hI : r*K ≤ m) (hO : 4*(r*g) ≤ 5*N) (hf : 4*F.card ≤ b*g)
    (hsmall : δ*P-h₀ ≤ L/2) (π : OrderPair m N) :
    let A := nodeOrder σ τ I c K g L M q J h₀ δ ε P D
    let X := chainBlock (π.1.toEmbedding.trans σ) (π.2.toEmbedding.trans τ)
      0 0 (b*K) (b*g-F.card) (-A.hi b) ∪ F
    q ≤ b → nodeRaw A F b π < -A.hi b → (∑ x ∈ X, c x) < -(b:ℝ)*L/2 := by
  intro A X hb ht
  have hpos : 0 ≤ A.hi b := by unfold ArtificialOrder.hi; positivity
  have hneg : -A.hi b ≤ A.hi b := by omega
  have hfail := node_raw_failure A F b π _ ht hneg
  change ¬ nodePass I c K g L M q J h₀ δ ε P D b X at hfail
  simp only [nodePass,ite_eq_right (not_lt.mpr hb),not_or,not_le] at hfail
  have h₁ : -((b:ℤ)*M) ≤ -((b:ℤ)*L) := by gcongr
  have fit := node_parent_room hrows hLM hMK hMg hI hO hf _ h₁ hneg
  let α := π.1.toEmbedding.trans σ
  let β := π.2.toEmbedding.trans τ
  have hα : univ.map α = univ.map σ := permuted_order_labels _ _
  have hβ : univ.map β = univ.map τ := permuted_order_labels _ _
  have he := (node_block_counts α β I F (by rwa [hα]) (by rwa [hβ]) (by rwa [hβ])
    b K g 0 0 (-A.hi b) (by omega) fit).2
  have he' : ((X ∩ I).card : ℝ) = ((b*K:ℕ):ℝ) + -((b:ℝ)*L) := by
    change ((X ∩ I).card : ℤ) = ((b*K:ℕ):ℤ) + -((b:ℤ)*L) at he
    exact_mod_cast he
  have hh := hfail.2.1
  rw [nodeResidual,he',Nat.cast_mul] at hh
  linarith only [hh,mul_le_mul_of_nonneg_left hsmall (Nat.cast_nonneg b : (0:ℝ) ≤ b)]

end Window.Pairs
