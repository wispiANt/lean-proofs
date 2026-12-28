module

public import Joined.Tree.CompletedCapStatistics
public import Joined.Tree.DesignatedRepairDominance

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowTree

variable {m N n : ℕ}

noncomputable def designatedEncodedCutoff (A : CompletedOrderData m N n) (R : Row n) (b : ℕ)
    (π : OrderPair m N) : ℕ := encodeCutoff (A.lo b) (designatedCompletedCutoff A R b π)

noncomputable def designatedEncodedMean (A : CompletedOrderData m N n) (R : Row n) (b : ℕ)
    (cap : AdjacentRankCap) : ℝ :=
  letI : CharZero ℝ := poolExpectCharZero
  (1-cap.weight)*(𝔼 π, ((min (designatedEncodedCutoff A R b π) (cap.cutoff+1) : ℕ) : ℝ)) +
    cap.weight*(𝔼 π, ((min (designatedEncodedCutoff A R b π) (cap.cutoff+2) : ℕ) : ℝ))

noncomputable def designatedSignedMean (A : CompletedOrderData m N n) (R : Row n) (b : ℕ)
    (cap : AdjacentRankCap) : ℝ := designatedEncodedMean A R b cap + (A.lo b : ℝ)-1

noncomputable def designatedCappedVariance (A : CompletedOrderData m N n) (R : Row n) (b : ℕ)
    (cap : AdjacentRankCap) (p : ℝ) : ℝ :=
  letI : CharZero ℝ := poolExpectCharZero
  let μ := designatedEncodedMean A R b cap
  (1-cap.weight)*(𝔼 π, |(min (designatedEncodedCutoff A R b π) (cap.cutoff+1) : ℕ)-μ|^p) +
    cap.weight*(𝔼 π, |(min (designatedEncodedCutoff A R b π) (cap.cutoff+2) : ℕ)-μ|^p)

noncomputable def designatedRisk (A : CompletedOrderData m N n) (R : Row n) (b : ℕ)
    (cap : AdjacentRankCap) (c h : ℝ) : ℝ :=
  designatedCappedVariance A R b cap (Nat.cast 2 : ℝ)+c*((designatedCappedVariance A R b cap h)^(1/h : ℝ))^2

noncomputable def designatedFailure (A : CompletedOrderData m N n) (R : Row n) (b : ℕ) : ℝ :=
  letI : CharZero ℝ := poolExpectCharZero
  𝔼 π, @ite ℝ (¬A.test b (designatedCompletedPool A R b π (A.mid b))) (Classical.propDecidable _) 1 0

/-- The parent cap mean and moments do not depend on either child
coin used to generate the coupled greedy experiment. -/
theorem designated_cap_independence (A : CompletedOrderData m N n) (R : Row n) (b : ℕ)
    (cap cap₁ cap₂ : AdjacentRankCap) (p : ℝ) :
    let S := (univ : Finset (Bool × Bool)) ×ˢ (univ : Finset (OrderPair m N))
    let w := pairedCapWeight cap₁.weight cap₂.weight
    let X (x : GreedyOrderPair m N) := designatedEncodedCutoff A R b x.2
    let mean := (1-cap.weight)*(∑ x ∈ S, w x*(min (X x) (cap.cutoff+1) : ℕ)) +
      cap.weight*(∑ x ∈ S, w x*(min (X x) (cap.cutoff+2) : ℕ))
    mean = designatedEncodedMean A R b cap ∧
      cappedCenteredPower S w X cap.cutoff cap.weight p mean = designatedCappedVariance A R b cap p := by
  intro S w X mean
  have hmarg (F : OrderPair m N → ℝ) : (∑ x ∈ S, w x*F x.2) = 𝔼 π, F π :=
    greedy_cap_order_marginal m N cap₁.weight cap₂.weight cap₁.normalized cap₂.normalized F
  have he : mean = designatedEncodedMean A R b cap := by
    dsimp only [mean,designatedEncodedMean]
    rw [hmarg (fun π => (min (designatedEncodedCutoff A R b π) (cap.cutoff+1) : ℕ)),
      hmarg (fun π => (min (designatedEncodedCutoff A R b π) (cap.cutoff+2) : ℕ))]
  refine ⟨he,?_⟩
  rw [he]
  dsimp only [cappedCenteredPower,designatedCappedVariance]
  rw [hmarg (fun π => |(min (designatedEncodedCutoff A R b π) (cap.cutoff+1) : ℕ)-designatedEncodedMean A R b cap|^p),
    hmarg (fun π => |(min (designatedEncodedCutoff A R b π) (cap.cutoff+2) : ℕ)-designatedEncodedMean A R b cap|^p)]

/-- Encoding the signed zero-start capped cutoff shifts all scores by
one fixed constant and preserves the associated centered moments. -/
theorem designated_cap_encoded_rank (A : CompletedOrderData m N n) (R : Row n) (b : ℕ)
    (cap : AdjacentRankCap) (coin : Bool) (π : OrderPair m N) :
    (designatedCappedBlock A R b cap coin π 0 0 : ℝ) =
      ((min (designatedEncodedCutoff A R b π) (if coin then cap.cutoff+2 else cap.cutoff+1) : ℕ) : ℝ)+
        (A.lo b : ℝ)-1 := by
  have hcap : designatedCappedBlock A R b cap coin π 0 0 =
      min (designatedCompletedCutoff A R b π) (A.lo b+cap.cutoff+(if coin then 1 else 0)) := by
    simp only [designatedCappedBlock,designatedCompletedCutoff,designatedCompletedPool,chainBlock_zero]
  have hLo : A.lo b ≤ designatedCompletedCutoff A R b π := (lastPassing_bounds (completed_clip_ordered A b) _).1
  have he := signed_cap_rank (A.lo b) (designatedCompletedCutoff A R b π) hLo cap.cutoff coin
  change encodeCutoff (A.lo b) _ = min (designatedEncodedCutoff A R b π) _ at he
  rw [← he,← hcap]
  have hk := Int.toNat_of_nonneg (sub_nonneg.mpr (designated_capped_block_bounds A R b cap coin π 0 0).1)
  unfold encodeCutoff
  rw [Nat.cast_add,Nat.cast_one,← Int.cast_natCast,hk]
  push_cast
  ring

/-- The actual signed mean and all centered powers on a fixed designated
pool match the encoded statistics used to choose the cap. -/
theorem designated_cap_signed_statistics (A : CompletedOrderData m N n) (R : Row n) (b : ℕ)
    (cap : AdjacentRankCap) (p : ℝ) :
    let X (c : Bool) (π : OrderPair m N) := designatedCappedBlock A R b cap c π 0 0
    let μ := designatedSignedMean A R b cap
    (∑ c : Bool, capCoinWeight cap.weight c*(𝔼 π, (X c π : ℝ))) = μ ∧
      (∑ c : Bool, capCoinWeight cap.weight c*(𝔼 π, |(X c π : ℝ)-μ|^p)) =
        designatedCappedVariance A R b cap p := by
  intro X μ
  let enc (c : Bool) (π : OrderPair m N) := min (designatedEncodedCutoff A R b π)
    (if c then cap.cutoff+2 else cap.cutoff+1)
  have hx (c : Bool) (π : OrderPair m N) : (X c π : ℝ) = (enc c π : ℝ)+(A.lo b : ℝ)-1 :=
    designated_cap_encoded_rank A R b cap c π
  have hy (c : Bool) (π : OrderPair m N) : (X c π : ℝ)-μ = (enc c π : ℝ)-designatedEncodedMean A R b cap := by
    rw [hx]
    dsimp only [μ,designatedSignedMean]
    ring
  constructor
  · simp_rw [hx,expect_sub_distrib,expect_add_distrib,Fintype.expect_const]
    simp only [Fintype.sum_bool,capCoinWeight,Bool.false_eq_true,ite_false,ite_true,μ,
      designatedSignedMean,designatedEncodedMean,enc]
    ring
  · simp_rw [hy]
    simp only [Fintype.sum_bool,capCoinWeight,Bool.false_eq_true,ite_false,ite_true,designatedCappedVariance,enc]
    exact add_comm ..

/-- In the joint designated experiment the first and second cutoff
marginals depend only on their respective cap and recipient set. -/
theorem designated_paired_cutoff_statistics (A : CompletedOrderData m N n) (R T : Row n) (a b : ℕ)
    (cap₁ cap₂ : AdjacentRankCap) (f : ℤ → ℝ) :
    let w := pairedCapWeight (m := m) (N := N) cap₁.weight cap₂.weight
    let X (π : GreedyOrderPair m N) := designatedCappedBlock A R a cap₁ π.1.1 π.2 0 0
    let Y (π : GreedyOrderPair m N) := designatedCappedBlock A T b cap₂ π.1.2 π.2 0 0
    (∑ π, w π*f (X π)) = (∑ c, capCoinWeight cap₁.weight c*𝔼 π, f (designatedCappedBlock A R a cap₁ c π 0 0)) ∧
    (∑ π, w π*f (Y π)) = (∑ c, capCoinWeight cap₂.weight c*𝔼 π, f (designatedCappedBlock A T b cap₂ c π 0 0)) := by
  intro w X Y
  constructor <;> rw [pairedCapWeight_expect]
  · simp only [Fintype.sum_bool,capCoinWeight,Bool.false_eq_true,ite_false,ite_true,X]
    ring
  · simp only [Fintype.sum_bool,capCoinWeight,Bool.false_eq_true,ite_false,ite_true,Y]
    ring

end WindowTree
