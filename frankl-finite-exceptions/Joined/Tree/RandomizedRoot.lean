module

public import Joined.Tree.CompletedNodeLaw
public import Joined.Tree.OppositeOrder

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowTree

variable {m N n : ℕ}

/-- The mean computed in encoded coordinates is the actual signed
mean with its independent adjacent-cap coin. -/
theorem completed_node_signed_mean (A : CompletedOrderData m N n) (b : ℕ)
    (cap : AdjacentRankCap) :
    let T (coin : Bool) (π : OrderPair m N) :=
      min (A.cutoff b π) (A.lo b+cap.cutoff+(if coin then 1 else 0))
    A.signedMean b cap =
      (∑ coin, capCoinWeight cap.weight coin*(𝔼 π, (T coin π : ℝ))) := by
  intro T
  have hclip : A.lo b ≤ A.hi b := le_trans
    (show A.lo b ≤ 0 from mul_nonpos_of_nonpos_of_nonneg (by omega) (by positivity))
    (show 0 ≤ A.hi b from mul_nonneg (by positivity) (by positivity))
  have hLo (π : OrderPair m N) : A.lo b ≤ A.cutoff b π :=
    (lastPassing_bounds hclip (fun z => A.test b (A.pool b π z))).1
  have hcap (coin : Bool) : A.lo b ≤ A.lo b+(cap.cutoff : ℤ)+(if coin then 1 else 0) := by
    split <;> omega
  have hcast (coin : Bool) (π : OrderPair m N) :
      (T coin π : ℝ) = ((min (A.encodedCutoff b π)
        (if coin then cap.cutoff+2 else cap.cutoff+1) : ℕ) : ℝ)+(A.lo b : ℝ)-1 := by
    have ht : A.lo b ≤ T coin π := le_min (hLo π) (hcap coin)
    have he := signed_cap_rank (A.lo b) (A.cutoff b π) (hLo π) cap.cutoff coin
    change encodeCutoff (A.lo b) (T coin π) =
      min (A.encodedCutoff b π) (if coin then cap.cutoff+2 else cap.cutoff+1) at he
    rw [← he]
    have hk := Int.toNat_of_nonneg (sub_nonneg.mpr ht)
    unfold encodeCutoff
    rw [Nat.cast_add,Nat.cast_one,← Int.cast_natCast,hk]
    push_cast
    ring
  simp only [CompletedOrderData.signedMean, CompletedOrderData.encodedMean,Fintype.sum_bool,
    capCoinWeight,Bool.false_eq_true, ite_false, ite_true]
  simp_rw [hcast,expect_sub_distrib,expect_add_distrib,Fintype.expect_const]
  simp only [Bool.false_eq_true,ite_false,ite_true]
  ring

/-- A deterministic bound on both opposite reads gives the same bound
for the sum of the means with independent randomized caps. -/
theorem completed_node_randomized_root_mean (A : CompletedOrderData m N n)
    (l r : ℕ) (capL capR : AdjacentRankCap) (J₀ : ℤ)
    (hroot : ∀ coinL coinR : Bool, ∀ π : OrderPair m N,
      min (A.cutoff l π) (A.lo l+capL.cutoff+(if coinL then 1 else 0)) +
      min (A.cutoff r (π.1*Fin.revPerm,π.2*Fin.revPerm))
        (A.lo r+capR.cutoff+(if coinR then 1 else 0)) < J₀) :
    A.signedMean l capL+A.signedMean r capR ≤ (J₀ : ℝ)-1 := by
  let L (c : Bool) (π : OrderPair m N) :=
    min (A.cutoff l π) (A.lo l+capL.cutoff+(if c then 1 else 0))
  let R (c : Bool) (π : OrderPair m N) :=
    min (A.cutoff r π) (A.lo r+capR.cutoff+(if c then 1 else 0))
  let w := capCoinWeight capL.weight
  let v := capCoinWeight capR.weight
  have hw := cap_coin_normalized capL.weight capL.normalized
  have hv := cap_coin_normalized capR.weight capR.normalized
  have h (c d : Bool) : (𝔼 π, (L c π : ℝ))+(𝔼 π, (R d π : ℝ)) ≤ (J₀ : ℝ)-1 :=
    opposite_root_mean (L c) (R d) J₀ (hroot c d)
  rw [completed_node_signed_mean,completed_node_signed_mean]
  dsimp only
  change (∑ c, w c*(𝔼 π, (L c π : ℝ)))+(∑ d, v d*(𝔼 π, (R d π : ℝ))) ≤ _
  have hw' : ∑ c, w c = 1 := hw.2
  have hv' : ∑ d, v d = 1 := hv.2
  have hL (c : Bool) :
      (∑ d, (w c*v d)*(𝔼 π, (L c π : ℝ))) = w c*(𝔼 π, (L c π : ℝ)) := by
    calc
      _ = (w c*(𝔼 π, (L c π : ℝ)))*(∑ d, v d) := by
        rw [mul_sum]
        exact sum_congr rfl (fun d _ => by ring)
      _ = _ := by rw [hv',mul_one]
  have hR :
      (∑ c, ∑ d, (w c*v d)*(𝔼 π, (R d π : ℝ))) =
        ∑ d, v d*(𝔼 π, (R d π : ℝ)) := by
    simp only [mul_assoc,← mul_sum,← sum_mul,hw',one_mul]
  calc
    _ = ∑ c, ∑ d, (w c*v d)*((𝔼 π, (L c π : ℝ))+(𝔼 π, (R d π : ℝ))) := by
      simp only [mul_add,sum_add_distrib,hL,hR]
    _ ≤ ∑ c, ∑ d, (w c*v d)*((J₀ : ℝ)-1) := sum_le_sum fun c _ =>
      sum_le_sum fun d _ => mul_le_mul_of_nonneg_left (h c d) (mul_nonneg (hw.1 c) (hv.1 d))
    _ = _ := by
      simp only [mul_assoc,← mul_sum,← sum_mul,hw',hv',one_mul]

end WindowTree
