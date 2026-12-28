module

public import Joined.Last.Levels
public import Joined.MergerOverlapAverage

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

/-- A uniform disjoint row pair, with independent label populations
in its inside and outside parts. -/
noncomputable def disjointRankMean {n m : ℕ} (a b k l : ℕ)
    (F : Row n → Row m → Row n → Row m → ℝ) : ℝ :=
  Last.Lev.realExpect (slice n a) (fun U =>
    Last.Lev.realExpect (slice m b) (fun V =>
      Last.Lev.realExpect (Uᶜ.powersetCard k) (fun X =>
        Last.Lev.realExpect (Vᶜ.powersetCard l) (fun Y => F U V X Y))))

private theorem disjoint_overlap_rows {n k : ℕ} (X : Row n) :
    overlapSlice X k 0 = Xᶜ.powersetCard k := by
  ext Y
  simp [overlapSlice,slice,mem_powersetCard,subset_compl_iff_disjoint_left,
    disjoint_iff_inter_eq_empty,inter_comm X Y,and_comm]

/-- The sequential disjoint draw is the same product law as
conditioning both unordered row pairs on zero overlap. -/
theorem disjoint_rank_mean_overlap_law {n m a b k l : ℕ}
    (ha : a ≤ n) (hb : b ≤ m) (F : Row n → Row m → Row n → Row m → ℝ) :
    disjointRankMean a b k l F =
      𝔼 P ∈ (slice n a ×ˢ slice n k).filter (fun P => (P.1 ∩ P.2).card = 0),
        𝔼 Q ∈ (slice m b ×ˢ slice m l).filter (fun Q => (Q.1 ∩ Q.2).card = 0),
          F P.1 Q.1 P.2 Q.2 := by
  unfold disjointRankMean
  change (𝔼 U ∈ slice n a, 𝔼 V ∈ slice m b,
    𝔼 X ∈ Uᶜ.powersetCard k, 𝔼 Y ∈ Vᶜ.powersetCard l, F U V X Y) = _
  rw [merger_overlap_pair_expectation ha]
  simp only [disjoint_overlap_rows]
  apply expect_congr rfl
  intro U _
  have h (X : Row n) :
      (𝔼 Q ∈ (slice m b ×ˢ slice m l).filter (fun Q => (Q.1 ∩ Q.2).card = 0), F U Q.1 X Q.2) =
        𝔼 V ∈ slice m b, 𝔼 Y ∈ Vᶜ.powersetCard l, F U V X Y := by
    rw [merger_overlap_pair_expectation hb]
    simp only [disjoint_overlap_rows]
  simp only [h]
  exact expect_comm _ _ _

/-- Exchanging the two rows preserves the disjoint law with its
correspondingly exchanged widths. -/
theorem disjoint_rank_mean_symm {n m a b k l : ℕ}
    (ha : a ≤ n) (hb : b ≤ m) (hk : k ≤ n) (hl : l ≤ m)
    (F : Row n → Row m → Row n → Row m → ℝ) :
    disjointRankMean a b k l F = disjointRankMean k l a b (fun X Y U V => F U V X Y) := by
  rw [disjoint_rank_mean_overlap_law ha hb,disjoint_rank_mean_overlap_law hk hl]
  apply expect_equiv (Equiv.prodComm _ _)
  · intro p
    simp only [mem_filter,mem_product,Equiv.prodComm_apply,Prod.fst_swap,Prod.snd_swap]
    rw [inter_comm p.1 p.2,and_comm (a := p.1 ∈ slice n a)]
  · intro p _
    apply expect_equiv (Equiv.prodComm _ _)
    · intro q
      simp only [mem_filter,mem_product,Equiv.prodComm_apply,Prod.fst_swap,Prod.snd_swap]
      rw [inter_comm q.1 q.2,and_comm (a := q.1 ∈ slice m b)]
    · intro q _
      rfl

end WindowRanks
