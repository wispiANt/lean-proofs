module

public import Joined.FirstStopFrozenLoss
public import Joined.FrozenCutoffRestriction
public import Joined.FrozenTrialCopies

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

noncomputable def aggregateFirstStopRank {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (z : ℤ) (A : Row a.n)
    (x : AggregateOrders (initialSegment a.n b.m) A × Fin f.count) : ℤ :=
  clippedCutoff (max (-(M : ℤ)) (z-L)-1) (min L (z+M))
    (fun i => i = -(M : ℤ) ∨ f.test x.2 i (aggregatePrefix b A x.1 i) = true)

noncomputable def aggregateRemainderBit {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (z : ℤ) (A : Row a.n)
    (i : ℤ) (x : AggregateOrders (initialSegment a.n b.m) A × Fin f.count)
    (v : Fin f.count) : Bool :=
  if max (-(M : ℤ)) (z-L) ≤ i then
    if z-i ≤ -(M : ℤ) then true
    else f.test v (z-i) (aggregateRemainder b A x.1 i (z-i))
  else false

noncomputable def aggregateFirstStopWeight {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (A : Row a.n)
    (x : AggregateOrders (initialSegment a.n b.m) A × Fin f.count) : ℝ :=
  f.weight x.2 / (Fintype.card (AggregateOrders (initialSegment a.n b.m) A) : ℝ)

private theorem aggregate_trial_bit_iff {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (z : ℤ) (A : Row a.n)
    (x : AggregateOrders (initialSegment a.n b.m) A) (u v : Fin f.count) :
    aggregateOutcomePass f z A (x,u,v) ↔
      aggregateRemainderBit f z A (aggregateFirstStopRank f z A (x,u)) (x,u) v = true := by
  classical
  unfold aggregateOutcomePass aggregateRemainderBit aggregateFirstStopRank
  dsimp only
  split_ifs <;> simp_all

open Classical in
/-- Summing the selected-row discrepancy over the possible first stops on
a frozen aggregate costs at most twice the Bernoulli variance of its
actual aggregate trial. The remainder is averaged over its private choice. -/
theorem aggregate_first_stop_discrepancy_bound {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hf : f.Valid) (z : ℤ) (A : Row a.n) :
    let s := aggregateFirstStopRank f z A
    let J := univ.image s
    let H := aggregateTrialPass f z A
    (∑ i ∈ J, ∑ x, if s x = i then
      aggregateFirstStopWeight f A x *
        |H-(∑ v, f.weight v*(if aggregateRemainderBit f z A i x v then 1 else 0))| else 0) ≤
      2*H*(1-H) := by
  classical
  intro s J H
  have hDen : (Fintype.card (AggregateOrders (initialSegment a.n b.m) A) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero (α := AggregateOrders (initialSegment a.n b.m) A))
  have hNorm : ∑ x, aggregateFirstStopWeight f A x = 1 := by
    simp only [aggregateFirstStopWeight,Fintype.sum_prod_type,← sum_div,hf.2.1,sum_const,
      card_univ,nsmul_eq_mul,mul_one,div_self hDen]
  apply first_stop_frozen_loss_bound (aggregateFirstStopWeight f A) f.weight J s
    (fun x => div_nonneg (hf.1 x.2) (by positivity)) hf.1 hNorm hf.2.1
    (fun x => mem_image_of_mem _ (mem_univ x)) (aggregateRemainderBit f z A) H
    (frozen_aggregate_trial_probability f hf z A)
  change aggregateTrialPass f z A = _
  rw [aggregate_trial_outcome_probability]
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type (f := fun x => ∑ v, _)]
  simp only [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  apply sum_congr rfl
  intro w _
  rw [aggregate_trial_bit_iff f z A (x,u) v w]
  simp only [s,aggregateOutcomeWeight,aggregateFirstStopWeight]
  ring

end WindowRanks
