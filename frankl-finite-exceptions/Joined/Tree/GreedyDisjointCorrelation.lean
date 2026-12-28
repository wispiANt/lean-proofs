module

public import Joined.Tree.CapCoins
public import Joined.Tree.MergerSurvivalSpread
public import Joined.Tree.PoolNegativeAssociation

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowTree

/-- With no overlap, the two actual blocks have the negative association
of disjoint rows, including when the children have different sizes. -/
theorem greedy_disjoint_rank_correlation {m N a b c d : ℕ}
    (hi : a+c ≤ m) (ho : b+d ≤ N) (f g : RowPair m N → ℝ)
    (hf : PartIncreasing a b f) (hg : PartIncreasing c d g) :
    (𝔼 π : Equiv.Perm (Fin m), 𝔼 τ : Equiv.Perm (Fin N),
      f (orderPrefix π.toEmbedding a, orderPrefix τ.toEmbedding b) *
        g (orderInterval π.toEmbedding a c, orderInterval τ.toEmbedding b d)) ≤
      (𝔼 X ∈ productSlice m N a b, f X) * (𝔼 Y ∈ productSlice m N c d, g Y) := by
  have hI (τ : Equiv.Perm (Fin N)) := greedy_disjoint_blocks_law hi (fun X =>
    f (X.1, orderPrefix τ.toEmbedding b)*g (X.2, orderInterval τ.toEmbedding b d))
  have hO (X : Row m × Row m) := greedy_disjoint_blocks_law ho (fun Y =>
    f (X.1,Y.1)*g (X.2,Y.2))
  rw [expect_comm]
  simp_rw [hI]
  rw [expect_comm]
  simp_rw [hO]
  have hI' : (slice m a ×ˢ slice m c).filter (fun X => (X.1 ∩ X.2).card = 0) =
      (slice m a ×ˢ slice m c).filter (fun X => Disjoint X.1 X.2) := by
    simp only [card_eq_zero, disjoint_iff_inter_eq_empty]
  have hO' : (slice N b ×ˢ slice N d).filter (fun X => (X.1 ∩ X.2).card = 0) =
      (slice N b ×ˢ slice N d).filter (fun X => Disjoint X.1 X.2) := by
    simp only [card_eq_zero, disjoint_iff_inter_eq_empty]
  rw [hI',hO',← pairExpectation_rearrange_sizes (fun XY => f XY.1*g XY.2)]
  simpa only [expectation, ← expect_eq_sum_div_card] using
    disjoint_product_correlation_sizes hi ho f g hf hg

/-- Independent cap coins preserve the nonpositive disjoint term. -/
theorem greedy_disjoint_private_correlation {m N a b c d : ℕ}
    (hi : a+c ≤ m) (ho : b+d ≤ N) (θ η : ℝ)
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (hη : η ∈ Set.Icc (0 : ℝ) 1)
    (f g : Bool → RowPair m N → ℝ)
    (hf : ∀ t, PartIncreasing a b (f t)) (hg : ∀ t, PartIncreasing c d (g t)) :
    (∑ t : Bool, ∑ u : Bool, capCoinWeight θ t*capCoinWeight η u*
      (𝔼 π : Equiv.Perm (Fin m), 𝔼 τ : Equiv.Perm (Fin N),
        f t (orderPrefix π.toEmbedding a, orderPrefix τ.toEmbedding b) *
        g u (orderInterval π.toEmbedding a c, orderInterval τ.toEmbedding b d))) ≤
      (∑ t : Bool, capCoinWeight θ t*(𝔼 X ∈ productSlice m N a b, f t X)) *
        (∑ u : Bool, capCoinWeight η u*(𝔼 Y ∈ productSlice m N c d, g u Y)) := by
  rw [sum_mul]
  refine sum_le_sum fun t _ => ?_
  rw [mul_sum]
  exact sum_le_sum fun u _ =>
    (mul_le_mul_of_nonneg_left (greedy_disjoint_rank_correlation hi ho (f t) (g u) (hf t) (hg u))
      (mul_nonneg ((cap_coin_normalized θ hθ).1 t) ((cap_coin_normalized η hη).1 u))).trans_eq
      (by ring)

end WindowTree
