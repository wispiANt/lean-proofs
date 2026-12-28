module

public import Joined.PrivateGroupRankBridge

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

/-- Truncating above the last possible successful rank does not
change the group cutoff of a private test. -/
theorem private_group_stop_eq {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hf : f.Valid) (o : FullPartOrders b)
    (s t : ℕ) (u : Fin f.count) :
    (privateGroupTests f).stop o s t u =
      clippedCutoff (-(M : ℤ)) L (fun j => f.test u j ((privateGroupTests f).row o s t j) = true) := by
  classical
  let D := privateGroupTests f
  have hL : L ≤ M := (hf.2.2 u).2.2.2.2.2.2.2.1
  have hUpper (j : ℤ) (hj : L < j) (X : Row a.n) : f.test u j X ≠ true := by
    have H := (hf.2.2 u).2.2.2.2.2.2.2.2.2.2.1 j hj X
    dsimp only at H
    intro h
    rw [if_pos h] at H
    norm_num at H
  have he : (Ioc (-(M : ℤ)) (M : ℤ)).filter (fun j => D.pass u j (D.row o s t j)) =
      (Ioc (-(M : ℤ)) L).filter (fun j => f.test u j (D.row o s t j) = true) := by
    ext j
    simp only [mem_filter,mem_Ioc,GroupRankTests.pass,GroupRankTests.low,
      GroupRankTests.high,Nat.one_mul,privateGroupTests,D]
    constructor
    · rintro ⟨⟨hlo,hhi⟩,hb|⟨_,hp⟩⟩
      · omega
      · refine ⟨⟨hlo,?_⟩,hp⟩
        by_contra! hn
        exact hUpper j hn _ hp
    · rintro ⟨⟨hlo,hhi⟩,hp⟩
      exact ⟨⟨hlo,hhi.trans hL⟩,Or.inr ⟨hhi.trans hL,hp⟩⟩
  unfold GroupRankTests.stop clippedCutoff GroupRankTests.low GroupRankTests.high
  simp only [Nat.one_mul,he,D]
  congr 1
  ext j
  simp

/-- The group row law on a private test is the delayed chain law. -/
theorem private_group_row_eq {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hm : b.m ≤ a.n) (o : FullPartOrders b)
    (s t : ℕ) (j : ℤ) :
    (privateGroupTests f).row o s t j =
      orderedSegment (rankPairInside b hm) (fullPartOrdersEquiv b hm o).1 s ((b.K : ℤ)+j).toNat ∪
        orderedSegment (rankPairOutside b hm) (fullPartOrdersEquiv b hm o).2 t ((b.g : ℤ)-j).toNat := by
  simpa only [GroupRankTests.row,Nat.one_mul] using full_part_orders_segment b hm o s _ t _

/-- The marginal cutoff of the one-child group experiment is the
actual cutoff with private continuation. -/
theorem private_group_stop_front {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hf : f.Valid) (hm : b.m ≤ a.n)
    (o : FullPartOrders b) (u : Fin f.count) :
    (privateGroupTests f).stop o 0 0 u = f.cutoff (fullPartOrdersEquiv b hm o) u := by
  rw [private_group_stop_eq f hf]
  unfold PrivateRankTests.cutoff
  simp_rw [private_group_row_eq f hm,private_ordered_prefix_row]

/-- The stationary marginal identifies all functions of the cutoff
in these two equivalent finite experiments. -/
theorem private_group_mean_eq {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hf : f.Valid) (hm : b.m ≤ a.n) (φ : ℤ → ℝ) :
    groupMean (privateGroupTests f) φ = f.average (fun o u => φ (f.cutoff o u)) := by
  unfold groupMean PrivateRankTests.average Window.expectation
  have h (o : FullPartOrders b) :
      (∑ u, (privateGroupTests f).weight u*φ ((privateGroupTests f).stop o 0 0 u)) =
        ∑ u, f.weight u*φ (f.cutoff (fullPartOrdersEquiv b hm o) u) := by
    apply sum_congr rfl
    intro u _
    rw [private_group_stop_front f hf hm o u]
    rfl
  rw [sum_congr rfl (fun o _ => h o),card_univ,card_univ,Fintype.card_congr (fullPartOrdersEquiv b hm)]
  exact congrArg (fun q : ℝ => q/(Fintype.card (ChainOrders b) : ℝ))
    (Equiv.sum_comp (fullPartOrdersEquiv b hm) (fun o => ∑ u, f.weight u*φ (f.cutoff o u)))

end WindowRanks
