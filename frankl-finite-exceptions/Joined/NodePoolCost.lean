module

public import Joined.NodeEventCost
public import Joined.NodePoolUniform
public import Joined.NodeRoundedLoss

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

noncomputable def nodePoolIndicator {n : ℕ} (I : Row n) (c : Fin n → ℝ) (K g L M q J : ℕ)
    (h₀ δ ε P : ℝ) (D : Family n) (b : ℕ) (i : ℤ) (X : Row n) : ℝ :=
  @ite ℝ (nodePoolEvent I c K g L M q J h₀ δ ε P D b i X) (Classical.propDecidable _) 1 0

theorem node_pool_cost {m N n a b r : ℕ}
    (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n) (I R S : Row n)
    (c : Fin n → ℝ) (K g L M q J : ℕ) (h₀ δ ε P : ℝ) (D : Family n)
    (hin : univ.map σ ⊆ I) (hout : Disjoint (univ.map τ ∪ (R∪S)) I)
    (hfree : Disjoint (univ.map σ ∪ univ.map τ) (R∪S)) (hRS : Disjoint R S)
    (hc : NodeScore I c) (hD : Shifted D)
    (hq : 2 ≤ q) (ht : (a < q ∧ b < q ∧ a+b ≤ q+2) ∨ (q ≤ a ∧ q ≤ b))
    (hab : a ≤ 4*b) (hba : b ≤ 4*a)
    (hm : M = 10*q*L) (hP : 0 ≤ P) (he : 0 ≤ ε) (hed : ε ≤ δ/(100*q))
    (hrows : 5*(a+b) ≤ 3*r) (hMK : 8*M ≤ K) (hMg : 8*M ≤ g)
    (hI : r*K ≤ m) (hO : 4*(r*g) ≤ 5*N) (hrg : 8 ≤ r*g)
    (hR : 4*R.card ≤ a*g) (hS : 4*S.card ≤ b*g)
    (C : ℝ) (hC : 0 ≤ C) (hcoef : ∀ x, |c x| ≤ C) (hs : 2*C+1 ≤ δ*P/(20*q))
    (hb : 0 < a+b) (p t : AdjacentRankCap) :
    let A := nodeOrder σ τ I c K g L M q J h₀ δ ε P D
    let B := ((a+b:ℕ):ℤ)
    let W := pairedCapWeight (m := m) (N := N) p.weight t.weight
    let T (x : GreedyOrderPair m N) := nodeRaw A (R ∪ S) (a+b) x.2
    let V (x : GreedyOrderPair m N) := nodeReplace A q (a+b) (T x) (nodeGreedy A R S a b p t x)
    (∑ z ∈ Ioc (A.lo (a+b)) (A.hi (a+b)), ∑ x,
      if T x < z ∧ z ≤ V x then W x else 0) / (B:ℝ) ≤
      ∑ i ∈ Ioc (-(L:ℤ)) L, 𝔼 X ∈ slice m ((((a+b)*K:ℕ):ℤ)+B*i).toNat,
        𝔼 Y ∈ slice N ((((a+b)*g-(R∪S).card:ℕ):ℤ)-B*i).toNat,
          nodePoolIndicator I c K g L M q J h₀ δ ε P D (a+b) i ((X.map σ ∪ Y.map τ) ∪ (R∪S)) := by
  intro A B W T V
  let f := nodePoolIndicator I c K g L M q J h₀ δ ε P D (a+b)
  let F (i : ℤ) (π : OrderPair m N) := f i (chainBlock (π.1.toEmbedding.trans σ)
    (π.2.toEmbedding.trans τ) 0 0 ((a+b)*K) ((a+b)*g-(R∪S).card) (B*i) ∪ (R∪S))
  have hf (i : ℤ) (π : OrderPair m N) : 0 ≤ F i π := by
    unfold F f nodePoolIndicator
    split <;> norm_num
  have hB : 0 < B := by dsimp [B]; omega
  apply le_trans (node_event_cost p t B hB _ (Ioc (-(L:ℤ)) L) T V F hf ?_)
  · refine le_of_eq (sum_congr rfl fun i hi => ?_)
    have hlm : L ≤ M := by rw [hm]; nlinarith
    have hF : 4*(R∪S).card ≤ (a+b)*g := by rw [card_union_of_disjoint hRS,Nat.add_mul]; omega
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hi
    have h₁ : -(B*M) ≤ B*i := by
      rw [← mul_neg]
      exact mul_le_mul_of_nonneg_left (by omega) hB.le
    have h₂ := mul_le_mul_of_nonneg_left hu hB.le
    have h := node_parent_room hrows hlm hMK hMg hI hO hF _ h₁ h₂
    exact node_pool_uniform σ τ (R∪S) ((a+b)*K) ((a+b)*g-(R∪S).card) (B*i) (f i)
      (by omega) (by omega)
  · intro z _ x hz hv
    obtain ⟨hi,hh⟩ := node_rounded_loss σ τ I R S c K g L M q J h₀ δ ε P D
      hin hout hfree hRS hc hD hq ht hab hba hm hP he hed hrows hMK hMg hI hO hrg hR hS
      C hC hcoef hs p t x z hz hv
    exact ⟨hi,ite_eq_left hh⟩

end Window.Pairs
