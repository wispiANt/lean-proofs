module

public import Joined.FrozenAggregateGreedy

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

open Classical in
/-- Two independent copies of a normalized finite passing trial have
the usual conditional at-least-one probability. -/
theorem two_copies_pass_probability {Ω : Type*} [Fintype Ω] (w : Ω → ℝ)
    (hw : ∑ x, w x = 1) (P : Ω → Prop) :
    let p := ∑ x, w x*(if P x then (1 : ℝ) else 0)
    (∑ x, ∑ y, w x*w y*(if P x ∨ P y then (1 : ℝ) else 0)) = 2*p-p^2 := by
  classical
  intro p
  have h (x y : Ω) : (if P x ∨ P y then (1 : ℝ) else 0) =
      (if P x then 1 else 0)+(if P y then 1 else 0)-
        (if P x then 1 else 0)*(if P y then 1 else 0) := by
    by_cases hx : P x <;> by_cases hy : P y <;> norm_num [hx,hy]
  let b (x : Ω) := if P x then (1 : ℝ) else 0
  have inner (x : Ω) :
      (∑ y, w x*w y*(if P x ∨ P y then (1 : ℝ) else 0)) =
        w x*(b x+p-b x*p) := by
    simp only [h,← show ∀ x, b x = (if P x then (1 : ℝ) else 0) from fun _ => rfl]
    rw [mul_sub,mul_add]
    simp only [mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,mul_assoc,← mul_sum]
    have hOne : (∑ y, w y*b x) = b x := by rw [← sum_mul,hw,one_mul]
    have hTwo : (∑ y, w y*(b x*b y)) = b x*p := by
      calc
        _ = ∑ y, b x*(w y*b y) := sum_congr rfl fun _ _ => by ring
        _ = _ := by rw [← mul_sum]
    rw [hOne,hTwo]
  rw [sum_congr rfl (fun x _ => inner x)]
  simp only [mul_sub,mul_add,sum_add_distrib,sum_sub_distrib,← sum_mul,hw,one_mul]
  have hThree : (∑ x, w x*(b x*p)) = p*p := by
    simp only [← mul_assoc,← sum_mul]
    rfl
  rw [hThree]
  change p+p-p*p = _
  ring

/-- The normalized finite outcome for one private aggregate trial. -/
abbrev AggregateTrialOutcome {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (A : Row a.n) :=
  AggregateOrders (initialSegment a.n b.m) A × Fin f.count × Fin f.count

noncomputable def aggregateOutcomeWeight {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (A : Row a.n) (x : AggregateTrialOutcome f A) : ℝ :=
  (f.weight x.2.1*f.weight x.2.2) / (Fintype.card (AggregateOrders (initialSegment a.n b.m) A) : ℝ)

noncomputable def aggregateOutcomePass {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (z : ℤ) (A : Row a.n) (x : AggregateTrialOutcome f A) : Prop :=
  let lo := max (-(M : ℤ)) (z-L)
  let hi := min L (z+M)
  let i := clippedCutoff (lo-1) hi
    (fun j => j = -(M : ℤ) ∨ f.test x.2.1 j (aggregatePrefix b A x.1 j) = true)
  lo ≤ i ∧ (z-i ≤ -(M : ℤ) ∨ f.test x.2.2 (z-i) (aggregateRemainder b A x.1 i (z-i)) = true)

private theorem aggregate_outcome_weights_sum {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hf : f.Valid) (A : Row a.n) :
    (∑ x : AggregateTrialOutcome f A, aggregateOutcomeWeight f A x) = 1 := by
  have hn : (Fintype.card (AggregateOrders (initialSegment a.n b.m) A) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  simp only [AggregateTrialOutcome,Fintype.sum_prod_type,aggregateOutcomeWeight,← sum_div,
    ← mul_sum,hf.2.1,mul_one,sum_const,nsmul_eq_mul,card_univ,div_self hn]

set_option maxHeartbeats 800000 in
open Classical in
/-- The finite outcome law gives exactly the field H_z, with the same
joint probabilities of orders and private choices. -/
theorem aggregate_trial_outcome_probability {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (z : ℤ) (A : Row a.n) :
    aggregateTrialPass f z A =
      ∑ x : AggregateTrialOutcome f A, aggregateOutcomeWeight f A x*
        (if aggregateOutcomePass f z A x then (1 : ℝ) else 0) := by
  classical
  unfold aggregateTrialPass expectation
  rw [card_univ]
  simp only [AggregateTrialOutcome,Fintype.sum_prod_type,aggregateOutcomeWeight,
    div_mul_eq_mul_div,← sum_div,aggregateOutcomePass]
  apply congrArg (fun x : ℝ => x/(Fintype.card (AggregateOrders (initialSegment a.n b.m) A) : ℝ))
  apply sum_congr rfl
  intro o _
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  apply sum_congr rfl
  intro w _
  congr 1
  split_ifs <;> simp_all [not_lt] <;> omega

open Classical in
/-- The two-copy gain is for the actual frozen aggregate trials with
independent orders and private choices, conditional on the aggregate. -/
theorem aggregate_two_trial_probability {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hf : f.Valid) (z : ℤ) (A : Row a.n) :
    (∑ x : AggregateTrialOutcome f A, ∑ y : AggregateTrialOutcome f A,
      aggregateOutcomeWeight f A x*aggregateOutcomeWeight f A y*
        (if aggregateOutcomePass f z A x ∨ aggregateOutcomePass f z A y then (1 : ℝ) else 0)) =
      2*aggregateTrialPass f z A-(aggregateTrialPass f z A)^2 := by
  rw [aggregate_trial_outcome_probability]
  exact two_copies_pass_probability (aggregateOutcomeWeight f A)
    (aggregate_outcome_weights_sum f hf A) (aggregateOutcomePass f z A)

end WindowRanks
