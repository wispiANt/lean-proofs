module

public import Joined.Short.ChainPools
public import Joined.Tree.RankCapCutoff
public import Joined.Tree.SplitCutoffMean

@[expose] public section

/-! The cutoff of the merger tree at one row equals the chain cutoff of `Short`, for the same
pair of orders (`familyCutoff_eq_lastPassing` of `Short`). Hence every average agrees: law, mean, moments, rejection probabilities. -/

open Finset Filter Window WindowRanks WindowShort WindowTree
open scoped Topology BigOperators

namespace WindowCases

/-- The parts of the ground set used by the tree are disjoint. -/
theorem encoding_disjoint {a : Parameters} (b : Split a) (hm : b.m ≤ a.n) :
    Disjoint (univ.map (rankPairInside b hm)) (univ.map (rankPairOutside b hm)) := by
  have hi : univ.map (rankPairInside b hm) = initialSegment a.n b.m :=
    map_orderEmbOfFin_univ _ _
  have ho : univ.map (rankPairOutside b hm) = (initialSegment a.n b.m)ᶜ :=
    map_orderEmbOfFin_univ _ _
  rw [hi, ho]
  exact disjoint_compl_right

/-- **Transfer.** The one-row cutoff of the completed order data is `familyCutoff`,
for each pair of orders. -/
theorem clippedCutoff_eq_familyCutoff {a : Parameters} (b : Split a) (hm : b.m ≤ a.n)
    (hK : b.K ≤ a.d) {D : Family a.n} (hD : Admissible a D) {M L : ℕ} (J q : ℕ)
    (hM : M ≤ b.K) (hg : L ≤ b.g) (hI : b.K + L ≤ b.m) (hO : b.g + M ≤ b.N)
    (o : ChainOrders b) :
    (clippedOrderData b hm D L M J q).clippedCutoff 1 o = familyCutoff b D M L o := by
  rw [familyCutoff_eq_lastPassing hm D M L o]
  let A := clippedOrderData b hm D L M J q
  let σ := o.1.toEmbedding.trans A.inside
  let τ := o.2.toEmbedding.trans A.outside
  have hσ : univ.map σ = univ.map A.inside := permuted_order_labels _ _
  have hτ : univ.map τ = univ.map A.outside := permuted_order_labels _ _
  have hd' : Disjoint (univ.map σ) (univ.map τ) := by
    rw [hσ, hτ]; exact encoding_disjoint b hm
  have hD' (X : Row a.n) (hX : X ∈ D) : X.card = b.K+b.g := by
    have h := hD.1 X hX
    dsimp only [Split.g]
    omega
  simp only [clippedOrderData,CompletedOrderData.clippedCutoff,CompletedOrderData.lo,
    CompletedOrderData.hi,Nat.cast_one,neg_one_mul,one_mul,CompletedOrderData.pool]
  apply lastPassing_congr_active
  intro z hz
  have hh := mem_Ioc.mp hz
  have h := clipped_single_prefix_above_bottom D hD' σ τ hd' hM z hz (by omega) (by omega) hg
  rw [hσ] at h
  exact h

/-- Every average of the cutoff agrees, in particular the mean and all moments. -/
theorem expectation_familyCutoff {a : Parameters} (b : Split a) (hm : b.m ≤ a.n)
    (hK : b.K ≤ a.d) {D : Family a.n} (hD : Admissible a D) {M L : ℕ} (J q : ℕ)
    (hM : M ≤ b.K) (hg : L ≤ b.g) (hI : b.K + L ≤ b.m) (hO : b.g + M ≤ b.N) (G : ℤ → ℝ) :
    expectation (univ : Finset (ChainOrders b)) (fun o => G (familyCutoff b D M L o)) =
      𝔼 o, G ((clippedOrderData b hm D L M J q).clippedCutoff 1 o) := by
  simp only [clippedCutoff_eq_familyCutoff b hm hK hD J q hM hg hI hO]
  exact (expect_eq_sum_div_card univ _).symm

/-- The same for the last passing rank, without size conditions. -/
theorem expectation_familyCutoff' {a : Parameters} (b : Split a) (hm : b.m ≤ a.n)
    (D : Family a.n) (M L : ℕ) (G : ℤ → ℝ) :
    expectation (univ : Finset (ChainOrders b)) (fun o => G (familyCutoff b D M L o)) =
      𝔼 o : ChainOrders b, G (lastPassing (-(M : ℤ)) L (fun z =>
        chainPool (o.1.toEmbedding.trans (rankPairInside b hm))
          (o.2.toEmbedding.trans (rankPairOutside b hm)) b.K b.g z ∈ D)) := by
  simp only [familyCutoff_eq_lastPassing hm]
  exact (expect_eq_sum_div_card univ _).symm

/-- The mean is the signed rank sum of the passing and rejection probabilities. -/
theorem mean_familyCutoff {a : Parameters} (b : Split a) (hm : b.m ≤ a.n) (hK : b.K ≤ a.d)
    {D : Family a.n} (hD : Admissible a D) (hs : Shifted D) {M L : ℕ}
    (hM : M ≤ b.K) (hg : L ≤ b.g) (hI : b.K + L ≤ b.m) (hO : b.g + M ≤ b.N) :
    expectation (univ : Finset (ChainOrders b)) (fun o => (familyCutoff b D M L o : ℝ)) =
      (∑ i ∈ range L, b.p D (i+1 : ℕ)) - ∑ i ∈ range M, b.reject D i := by
  rw [expectation_familyCutoff b hm hK hD 0 0 hM hg hI hO fun z => (z : ℝ)]
  exact split_clipped_leaf_mean b hm hK D hD hs L M 0 0 hM hg hI hO

end WindowCases
