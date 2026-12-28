module

public import Joined.NodeBottomFailure
public import Joined.NodePoolUniform

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_bottom_cost {m N n a b r : ℕ}
    (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n) (I R S : Row n)
    (c : Fin n → ℝ) (K g L M q J : ℕ) (h₀ δ ε P : ℝ) (D : Family n)
    (hin : univ.map σ ⊆ I) (hout : Disjoint (univ.map τ ∪ (R∪S)) I)
    (hfree : Disjoint (univ.map τ) (R∪S))
    (hrows : 5*(a+b) ≤ 3*r) (hLM : L ≤ M) (hMK : 8*M ≤ K) (hMg : 8*M ≤ g)
    (hI : r*K ≤ m) (hO : 4*(r*g) ≤ 5*N) (hf : 4*(R∪S).card ≤ (a+b)*g)
    (hsmall : δ*P-h₀ ≤ L/2) (p t : AdjacentRankCap) :
    let A := nodeOrder σ τ I c K g L M q J h₀ δ ε P D
    let W := pairedCapWeight (m := m) (N := N) p.weight t.weight
    let T (x : GreedyOrderPair m N) := nodeRaw A (R ∪ S) (a+b) x.2
    let G := nodeGreedy A R S a b p t
    let V (x : GreedyOrderPair m N) := nodeReplace A q (a+b) (T x) (G x)
    let B := ((a+b:ℕ):ℝ)
    let z := -A.hi (a+b)
    (∑ x, W x*((G x:ℝ)-V x)) ≤
      2*B*M * (𝔼 X ∈ slice m ((((a+b)*K:ℕ):ℤ)+z).toNat,
        𝔼 Y ∈ slice N ((((a+b)*g-(R∪S).card:ℕ):ℤ)-z).toNat,
          if q ≤ a+b ∧ (∑ x ∈ (X.map σ ∪ Y.map τ) ∪ (R∪S), c x) < -B*L/2 then (1:ℝ) else 0) := by
  intro A W T G V B z
  let f (X : Row n) := if q ≤ a+b ∧ (∑ x ∈ X, c x) < -B*L/2 then (1:ℝ) else 0
  let F (π : OrderPair m N) := f (chainBlock (π.1.toEmbedding.trans σ) (π.2.toEmbedding.trans τ)
    0 0 ((a+b)*K) ((a+b)*g-(R∪S).card) z ∪ (R∪S))
  have h₁ : -(((a+b:ℕ):ℤ)*M) ≤ z := by
    change -(((a+b:ℕ):ℤ)*M) ≤ -(((a+b:ℕ):ℤ)*L)
    gcongr
  have h₂ : z ≤ ((a+b:ℕ):ℤ)*L := neg_le_self (by change (0:ℤ) ≤ ((a+b:ℕ):ℤ)*L; positivity)
  have fit := node_parent_room hrows hLM hMK hMg hI hO hf z h₁ h₂
  have he := node_pool_uniform σ τ (R∪S) ((a+b)*K) ((a+b)*g-(R∪S).card) z f (by omega) (by omega)
  have hm : (∑ x, W x * F x.2) = 𝔼 π, F π := by
    unfold W
    rw [pairedCapWeight_expect]
    simp only [← sum_mul,← mul_sum,(cap_coin_normalized _ p.normalized).2,
      (cap_coin_normalized _ t.normalized).2,one_mul]
  rw [← he,← hm,mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [mul_left_comm]
  have hw : 0 ≤ W x := div_nonneg (mul_nonneg ((cap_coin_normalized _ p.normalized).1 _)
    ((cap_coin_normalized _ t.normalized).1 _)) (by positivity)
  apply mul_le_mul_of_nonneg_left _ hw
  unfold V nodeReplace
  split
  · next h =>
      have hx := node_bottom_failure σ τ I (R∪S) c K g L M q J h₀ δ ε P D hin hout hfree
        hrows hLM hMK hMg hI hO hf hsmall x.2 h.1 h.2
      have hh : F x.2 = 1 := ite_eq_left ⟨h.1,hx⟩
      rw [hh,mul_one]
      have hu : (G x:ℝ) ≤ B*L := by
        have u : G x ≤ ((a+b:ℕ):ℤ)*L := (node_greedy_bounds A R S a b q p t x).2.2.2
        unfold B
        exact_mod_cast u
      have hl : (A.lo (a+b):ℝ) = -B*M := by simp [A,ArtificialOrder.lo,nodeOrder,B]
      rw [hl]
      linarith only [hu,mul_le_mul_of_nonneg_left (show (L:ℝ) ≤ M by exact_mod_cast hLM)
        (show 0 ≤ B by unfold B; positivity)]
  · rw [sub_self]
    unfold B F f
    split <;> positivity

end Window.Pairs
