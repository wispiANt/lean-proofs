module

public import Joined.PrivateGroupCutoff

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

private theorem ordered_segment_embed_order {n m : ℕ} (e : Fin n ↪ Fin m)
    (p : Equiv.Perm (Fin n)) (s k : ℕ) :
    orderedSegment e p s k =
      orderedSegment (p.toEmbedding.trans e) (Equiv.refl _) s k := rfl

/-- The delayed two-row read in the group identity is the actual
greedy sum of the two private cutoffs. -/
theorem private_group_greedy_order_eq {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hf : f.Valid) (hm : b.m ≤ a.n)
    (o : FullPartOrders b) (u v : Fin f.count) :
    let D := privateGroupTests f
    let i := D.stop o 0 0 u
    let π := fullPartOrdersEquiv b hm o
    i+D.stop o (startInside b 1 i) (startOutside b 1 i) v =
      greedyOrderCutoffSum
        (π.1.toEmbedding.trans (rankPairInside b hm))
        (π.2.toEmbedding.trans (rankPairOutside b hm)) b.K b.g M L
        (fun j X => j = -(M : ℤ) ∨ f.test u j X = true)
        (fun j X => f.test v j X = true) := by
  classical
  intro D i π
  let e := π.1.toEmbedding.trans (rankPairInside b hm)
  let g := π.2.toEmbedding.trans (rankPairOutside b hm)
  let W (s t : ℕ) (j : ℤ) :=
    orderedSegment e (Equiv.refl _) s ((b.K : ℤ)+j).toNat ∪
      orderedSegment g (Equiv.refl _) t ((b.g : ℤ)-j).toNat
  have hRow (s t : ℕ) (j : ℤ) : (privateGroupTests f).row o s t j = W s t j := by
    rw [private_group_row_eq f hm,ordered_segment_embed_order,ordered_segment_embed_order]
    rfl
  have hFirst : i = clippedCutoff (-(M : ℤ)) L (fun j => j = -(M : ℤ) ∨ f.test u j (W 0 0 j) = true) := by
    change (privateGroupTests f).stop o 0 0 u = _
    rw [private_group_stop_eq f hf]
    simp_rw [hRow]
    unfold clippedCutoff
    congr 2
    ext j
    simp only [mem_filter]
    constructor
    · exact fun ⟨hj,hp⟩ => ⟨hj,Or.inr hp⟩
    · rintro ⟨hj,he|hp⟩
      · exact (ne_of_gt (mem_Ioc.mp hj).1 he).elim
      · exact ⟨hj,hp⟩
  have hSecond : D.stop o (startInside b 1 i) (startOutside b 1 i) v =
      clippedCutoff (-(M : ℤ)) L (fun j => f.test v j
        (W ((b.K : ℤ)+i).toNat ((b.g : ℤ)-i).toNat j) = true) := by
    change (privateGroupTests f).stop o _ _ v = _
    rw [private_group_stop_eq f hf]
    simp_rw [hRow,startInside,startOutside,Nat.one_mul]
  rw [hSecond]
  unfold greedyOrderCutoffSum
  change i+clippedCutoff (-(M : ℤ)) L _ =
    (clippedCutoff (-(M : ℤ)) L (fun j => j = -(M : ℤ) ∨ f.test u j (W 0 0 j) = true))+
      _
  rw [← hFirst]

/-- The merger test integrates the actual greedy cutoff over ambient
orders and the independent private choices. -/
theorem private_group_greedy_mean {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hf : f.Valid) (hm : b.m ≤ a.n) (φ : ℤ → ℝ) :
    mergedMean (privateGroupTests f) (privateGroupTests f) φ =
      ∑ u, ∑ v, f.weight u*f.weight v * (𝔼 π : ChainOrders b,
        φ (greedyOrderCutoffSum
          (π.1.toEmbedding.trans (rankPairInside b hm))
          (π.2.toEmbedding.trans (rankPairOutside b hm)) b.K b.g M L
          (fun j X => j = -(M : ℤ) ∨ f.test u j X = true)
          (fun j X => f.test v j X = true))) := by
  let D := privateGroupTests f
  let G (π : ChainOrders b) (u v : Fin f.count) :=
    greedyOrderCutoffSum (π.1.toEmbedding.trans (rankPairInside b hm))
      (π.2.toEmbedding.trans (rankPairOutside b hm)) b.K b.g M L
      (fun j X => j = -(M : ℤ) ∨ f.test u j X = true)
      (fun j X => f.test v j X = true)
  let E := fullPartOrdersEquiv b hm
  unfold mergedMean Window.expectation
  rw [← expect_eq_sum_div_card]
  change (𝔼 o : FullPartOrders b, ∑ u, ∑ v,
    let i := D.stop o 0 0 u
    f.weight u*f.weight v*φ (i+D.stop o (startInside b 1 i) (startOutside b 1 i) v)) =
    ∑ u, ∑ v, f.weight u*f.weight v*(𝔼 π : ChainOrders b, φ (G π u v))
  simp only [expect_sum_comm,← mul_expect]
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  apply congrArg (fun t => f.weight u*f.weight v*t)
  exact expect_equiv E (by simp) (fun o _ =>
    congrArg φ (private_group_greedy_order_eq f hf hm o u v))

end WindowRanks
