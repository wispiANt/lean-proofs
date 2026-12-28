module

public import Joined.Tree.ActualCutoffMoments
public import Joined.Tree.PrivateSingleCutoffDisintegration
public import Joined.Tree.PureTreeGeometry

@[expose] public section

open Finset Window WindowRanks
open scoped BigOperators

namespace WindowTree

/-- Fixed cubic and higher polynomial bounds on both rank tails
give absolute moments of the actual clipped cutoff, uniformly in
the clip length. -/
theorem bounded_actual_cutoff_moment {a : Parameters} (v : Split a) (hm : v.m ≤ a.n)
    (hK : v.K ≤ a.d) (D : Family a.n) (hD : Admissible a D) (hshift : Shifted D)
    (M L J q h p : ℕ) (hM : M ≤ v.K) (hg : L ≤ v.g)
    (hI : v.K+L ≤ v.m) (hO : v.g+M ≤ v.N) (hh : 2 ≤ h) (hp : h+1 ≤ p)
    (C : ℝ) (hC : 0 ≤ C)
    (hpos : ∀ j : ℕ, 1 ≤ j → j ≤ L → v.p D j ≤ C/(j : ℝ)^p)
    (hneg : ∀ j : ℕ, 1 ≤ j → j ≤ M → v.reject D j ≤ C/(j : ℝ)^p) :
    let A := clippedOrderData v hm D L M J q
    (𝔼 π : OrderPair v.m v.N, |(A.clippedCutoff 1 π : ℝ)|^h) ≤
      2*(h : ℝ)*(2+C*2^p) := by
  intro A
  have hsize (z : ℤ) (hz : z ∈ Ioc (-(M : ℤ)) (L : ℤ)) :
      0 ≤ (v.K : ℤ)+z ∧ (v.K : ℤ)+z ≤ v.m ∧ 0 ≤ (v.g : ℤ)-z ∧ (v.g : ℤ)-z ≤ v.N := by
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hz
    omega
  have h := actual_single_cutoff_absolute_moment v hm hK D hshift M L 1 h p (by decide) hh hp C 0 hC le_rfl
    hsize (fun j hj hL => by rw [Nat.cast_one,one_div_pow,mul_one_div]; exact hpos j hj hL)
    (fun j hj hM => by rw [Nat.cast_one,one_div_pow,mul_one_div,zero_div,add_zero]; exact hneg j hj hM)
  dsimp only at h
  have hcut (π : OrderPair v.m v.N) :
      A.clippedCutoff 1 π = lastPassing (-(M : ℤ)) L (fun z => chainPool
        (π.1.toEmbedding.trans (rankPairInside v hm)) (π.2.toEmbedding.trans (rankPairOutside v hm))
        v.K v.g z ∈ D) := by
    let σ := π.1.toEmbedding.trans (rankPairInside v hm)
    let τ := π.2.toEmbedding.trans (rankPairOutside v hm)
    have hσ : univ.map σ = univ.map A.inside := permuted_order_labels _ _
    have hτ : univ.map τ = univ.map A.outside := permuted_order_labels _ _
    have hd : Disjoint (univ.map σ) (univ.map τ) := by
      rw [hσ,hτ]
      exact (pure_tree_label_parts v hm).2.2.2.2.1
    have hf (X : Row a.n) (hX : X ∈ D) : X.card = v.K+v.g := by
      have h := hD.1 X hX
      dsimp only [Split.g]
      omega
    simp only [A,clippedOrderData,CompletedOrderData.clippedCutoff,CompletedOrderData.lo,
      CompletedOrderData.hi,Nat.cast_one,neg_one_mul,one_mul,CompletedOrderData.pool]
    apply lastPassing_congr_active
    intro z hz
    have hh := hsize z hz
    have he := clipped_single_prefix_above_bottom D hf σ τ hd hM z hz hh.2.1 hh.2.2.2 hg
    rwa [hσ] at he
  rw [expect_congr rfl (fun π _ => by rw [hcut])]
  convert h using 1 <;> ring

end WindowTree
