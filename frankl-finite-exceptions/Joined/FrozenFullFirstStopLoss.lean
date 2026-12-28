module

public import Joined.FrozenFullFirstStop
public import Joined.FrozenRankTestNest

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

private theorem frozen_order_prefix_extension {n m k : ℕ} (e : Fin n ↪ Fin m)
    (η : Fin k ↪ Fin n) (hk : k ≤ n) :
    ∃ π : Equiv.Perm (Fin n), ∀ l ≤ k,
      orderedSegment (η.trans e) (Equiv.refl _) 0 l = orderedSegment e π 0 l := by
  let c := Fin.castLEEmb hk
  obtain ⟨π,hπ⟩ := Equiv.Perm.exists_extending_pair c η c.injective η.injective
  have he : c.trans (π.toEmbedding.trans e) = η.trans e := by
    apply Function.Embedding.ext
    intro i
    change e (π (c i)) = e (η i)
    exact congrArg e (hπ i)
  refine ⟨π,fun l hl => ?_⟩
  rw [← he]
  exact ordered_segment_frozen_prefix e π 0 l hk (by omega)

theorem frozen_full_stop_agrees {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hf : f.Valid) (hm : b.m ≤ a.n)
    (U : Row b.m) (V : Row b.N)
    (hU : ∀ i ∈ Icc (-(M : ℤ)) L, ((b.K : ℤ)+i).toNat ≤ U.card)
    (hV : ∀ i ∈ Icc (-(M : ℤ)) L, ((b.g : ℤ)-i).toNat ≤ V.card)
    (x : AggregateOrders (initialSegment a.n b.m) (rankPairRow b hm (U,V)) × Fin f.count)
    (i : ℤ) (hi : i ∈ Icc (-(M : ℤ)) L) :
    (i = -(M : ℤ) ∨ f.test x.2 i (aggregatePrefix b (rankPairRow b hm (U,V)) x.1 i) = true) ↔
      i ≤ aggregateFullFirstStopRank f (rankPairRow b hm (U,V)) x := by
  obtain ⟨E,hE⟩ := frozen_aggregate_segment_coordinates b hm U V
  let η := E.symm x.1
  obtain ⟨p,hp⟩ := frozen_order_prefix_extension (rankPairInside b hm)
    (η.1.toEmbedding.trans (U.orderEmbOfFin rfl).toEmbedding)
    (U.card_le_univ.trans_eq (Fintype.card_fin _))
  obtain ⟨q,hq⟩ := frozen_order_prefix_extension (rankPairOutside b hm)
    (η.2.toEmbedding.trans (V.orderEmbOfFin rfl).toEmbedding)
    (V.card_le_univ.trans_eq (Fintype.card_fin _))
  have hRow (j : ℤ) (hj : j ∈ Icc (-(M : ℤ)) L) :
      aggregatePrefix b (rankPairRow b hm (U,V)) x.1 j = (chainOfOrders (p,q)).row j := by
    have hx : x.1 = E η := (E.apply_symm_apply _).symm
    rw [hx,aggregatePrefix,hE η,hp _ (hU j hj),hq _ (hV j hj)]
    exact private_ordered_prefix_row b hm (p,q) j
  have hCut : aggregateFullFirstStopRank f (rankPairRow b hm (U,V)) x = f.cutoff (p,q) x.2 := by
    unfold aggregateFullFirstStopRank PrivateRankTests.cutoff clippedCutoff
    congr 1
    ext j
    simp only [mem_insert,mem_filter]
    by_cases hj : j ∈ Ioc (-(M : ℤ)) L
    · rw [hRow j (mem_Icc.mpr ⟨(mem_Ioc.mp hj).1.le,(mem_Ioc.mp hj).2⟩)]
    · simp [hj]
  rw [hCut,hRow i hi]
  by_cases h : i = -(M : ℤ)
  · subst i
    exact iff_of_true (Or.inl rfl) (clippedCutoff_bounds _ _ (mem_Icc.mp hi).2 _).1
  · rw [or_iff_right h]
    exact (clipped_chain_survival f hf (p,q) x.2 i (lt_of_le_of_ne (mem_Icc.mp hi).1 (Ne.symm h))).symm

private theorem aggregate_outcome_full_bit {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hf : f.Valid) (hm : b.m ≤ a.n) (z : ℤ)
    (hz₁ : -2*(M : ℤ) ≤ z) (hz₂ : z ≤ 2*L)
    (U : Row b.m) (V : Row b.N)
    (hU : ∀ i ∈ Icc (-(M : ℤ)) L, ((b.K : ℤ)+i).toNat ≤ U.card)
    (hV : ∀ i ∈ Icc (-(M : ℤ)) L, ((b.g : ℤ)-i).toNat ≤ V.card)
    (o : AggregateOrders (initialSegment a.n b.m) (rankPairRow b hm (U,V))) (u v : Fin f.count) :
    let A := rankPairRow b hm (U,V)
    aggregateOutcomePass f z A (o,u,v) ↔
      aggregateFullRemainderBit f z A (aggregateFullFirstStopRank f A (o,u)) (o,u) v = true := by
  classical
  intro A
  rw [← aggregate_full_stop_same_bit f z A (o,u) v hz₁ hz₂
    (frozen_full_stop_agrees f hf hm U V hU hV (o,u))]
  unfold aggregateOutcomePass aggregateRemainderBit aggregateFirstStopRank
  dsimp only
  split_ifs <;> simp_all

open Classical in
/-- The discrepancy bound can use all actual first-row cutoffs in the
frozen order, including stops outside the feasible split interval. -/
theorem aggregate_full_first_stop_discrepancy {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hf : f.Valid) (hm : b.m ≤ a.n) (z : ℤ)
    (hz₁ : -2*(M : ℤ) ≤ z) (hz₂ : z ≤ 2*L)
    (U : Row b.m) (V : Row b.N)
    (hU : ∀ i ∈ Icc (-(M : ℤ)) L, ((b.K : ℤ)+i).toNat ≤ U.card)
    (hV : ∀ i ∈ Icc (-(M : ℤ)) L, ((b.g : ℤ)-i).toNat ≤ V.card) :
    let A := rankPairRow b hm (U,V)
    let s := aggregateFullFirstStopRank f A
    let J := univ.image s
    let H := aggregateTrialPass f z A
    (∑ i ∈ J, ∑ x, if s x = i then aggregateFirstStopWeight f A x *
        |H-(∑ v, f.weight v*(if aggregateFullRemainderBit f z A i x v then 1 else 0))| else 0) ≤
      2*H*(1-H) := by
  classical
  intro A s J H
  have hDen : (Fintype.card (AggregateOrders (initialSegment a.n b.m) A) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero (α := AggregateOrders (initialSegment a.n b.m) A))
  have hNorm : ∑ x, aggregateFirstStopWeight f A x = 1 := by
    simp only [aggregateFirstStopWeight,Fintype.sum_prod_type,← sum_div,hf.2.1,sum_const,
      card_univ,nsmul_eq_mul,mul_one,div_self hDen]
  apply first_stop_frozen_loss_bound (aggregateFirstStopWeight f A) f.weight J s
    (fun x => div_nonneg (hf.1 x.2) (by positivity)) hf.1 hNorm hf.2.1
    (fun x => mem_image_of_mem _ (mem_univ x)) (aggregateFullRemainderBit f z A) H
    (frozen_aggregate_trial_probability f hf z A)
  change aggregateTrialPass f z A = _
  rw [aggregate_trial_outcome_probability]
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type (f := fun x => ∑ v, _)]
  simp only [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro o _
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  apply sum_congr rfl
  intro w _
  have Hbit := aggregate_outcome_full_bit f hf hm z hz₁ hz₂ U V hU hV (o,u) v w
  dsimp only at Hbit
  rw [Hbit]
  simp only [s,A,aggregateOutcomeWeight,aggregateFirstStopWeight]
  ring

end WindowRanks
