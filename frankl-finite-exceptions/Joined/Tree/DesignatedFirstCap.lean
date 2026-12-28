module

public import Joined.Tree.DesignatedCapStatistics
public import Joined.Tree.FirstGroupEstimate

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowTree

variable {m N n : ℕ}

attribute [local instance] Classical.propDecidable

/-- The ordinary clipped width controls the risk of any adjacent-cap
law, independent of how the cap was chosen. -/
theorem designated_risk_from_clip (A : CompletedOrderData m N n) (R : Row n) (b : ℕ)
    (cap : AdjacentRankCap) (c h : ℝ) (hc : 0 ≤ c) (hh : 2 ≤ h) :
    designatedRisk A R b cap c h ≤ (1+c)*((b : ℝ)*(A.M+A.L))^2 := by
  let X (π : OrderPair m N) := designatedEncodedCutoff A R b π
  let B := ((b : ℝ)*(A.M+A.L))
  let Y (coin : Bool) (π : OrderPair m N) := ((min (X π) (if coin then cap.cutoff+2 else cap.cutoff+1) : ℕ) : ℝ)
  let μ := designatedEncodedMean A R b cap
  have hclip : A.lo b ≤ A.hi b := le_trans
    (show A.lo b ≤ 0 from mul_nonpos_of_nonpos_of_nonneg (by omega) (by positivity))
    (show 0 ≤ A.hi b from mul_nonneg (by positivity) (by positivity))
  have hB : B = (A.hi b : ℝ)-(A.lo b : ℝ) := by
    dsimp [B,CompletedOrderData.hi,CompletedOrderData.lo]
    push_cast
    ring
  have hX (π : OrderPair m N) : (1 : ℝ) ≤ X π ∧ (X π : ℝ) ≤ 1+B := by
    have hb := lastPassing_bounds hclip (fun z => A.test b (designatedCompletedPool A R b π z))
    change (1 : ℝ) ≤ (encodeCutoff (A.lo b) (designatedCompletedCutoff A R b π) : ℕ) ∧ _
    have ht : (((designatedCompletedCutoff A R b π-A.lo b).toNat : ℕ) : ℤ) = designatedCompletedCutoff A R b π-A.lo b :=
      Int.toNat_of_nonneg (sub_nonneg.mpr hb.1)
    have ht' : (((designatedCompletedCutoff A R b π-A.lo b).toNat : ℕ) : ℝ) = (designatedCompletedCutoff A R b π : ℝ)-(A.lo b : ℝ) := by
      exact_mod_cast ht
    have hle : (designatedCompletedCutoff A R b π : ℝ) ≤ A.hi b := by exact_mod_cast hb.2
    simp only [X,designatedEncodedCutoff,encodeCutoff,Nat.cast_add,Nat.cast_one,ht']
    rw [hB]
    have hb₀ : (A.lo b : ℝ) ≤ designatedCompletedCutoff A R b π := by exact_mod_cast hb.1
    exact ⟨by linarith,by linarith⟩
  have hY (coin : Bool) (π : OrderPair m N) : 1 ≤ Y coin π ∧ Y coin π ≤ 1+B := by
    refine ⟨?_,(Nat.cast_le.mpr (min_le_left ..)).trans (hX π).2⟩
    dsimp [Y]
    rw [← Nat.cast_one]
    exact_mod_cast le_min (by exact_mod_cast (hX π).1)
      (show 1 ≤ if coin then cap.cutoff+2 else cap.cutoff+1 by split <;> omega)
  have hmean (coin : Bool) :
      1 ≤ (𝔼 π, Y coin π) ∧ (𝔼 π, Y coin π) ≤ 1+B := by
    refine ⟨?_,?_⟩
    · rw [← Fintype.expect_const (ι := OrderPair m N) (1 : ℝ)]
      exact expect_le_expect (fun π _ => (hY coin π).1)
    · rw [← Fintype.expect_const (ι := OrderPair m N) (1+B)]
      exact expect_le_expect (fun π _ => (hY coin π).2)
  have hμ : 1 ≤ μ ∧ μ ≤ 1+B := by
    have h₀ := hmean false
    have h₁ := hmean true
    change 1 ≤ (1-cap.weight)*(𝔼 π, Y false π)+cap.weight*(𝔼 π, Y true π) ∧
      (1-cap.weight)*(𝔼 π, Y false π)+cap.weight*(𝔼 π, Y true π) ≤ 1+B
    have hw₀ := sub_nonneg.mpr cap.normalized.2
    have hw₁ := cap.normalized.1
    exact ⟨by nlinarith only [mul_le_mul_of_nonneg_left h₀.1 hw₀,mul_le_mul_of_nonneg_left h₁.1 hw₁],
      by nlinarith only [mul_le_mul_of_nonneg_left h₀.2 hw₀,mul_le_mul_of_nonneg_left h₁.2 hw₁]⟩
  have hvar (p : ℝ) (hp : 0 ≤ p) : designatedCappedVariance A R b cap p ≤ B^p := by
    have ht (coin : Bool) : (𝔼 π, |Y coin π-μ|^p) ≤ B^p := by
      rw [← Fintype.expect_const (ι := OrderPair m N) (B^p)]
      exact expect_le_expect (fun π _ => Real.rpow_le_rpow (abs_nonneg _)
        (abs_le.mpr ⟨by linarith only [(hY coin π).1,hμ.2],by linarith only [(hY coin π).2,hμ.1]⟩) hp)
    have h₀ := mul_le_mul_of_nonneg_left (ht false) (sub_nonneg.mpr cap.normalized.2)
    have h₁ := mul_le_mul_of_nonneg_left (ht true) cap.normalized.1
    change _ ≤ _ at h₀ h₁
    change (1-cap.weight)*(𝔼 π, |Y false π-μ|^p) + cap.weight*(𝔼 π, |Y true π-μ|^p) ≤ B^p
    nlinarith only [h₀,h₁]
  have hnon : 0 ≤ designatedCappedVariance A R b cap h := by
    unfold designatedCappedVariance
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr cap.normalized.2)
      (expect_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _))
      (mul_nonneg cap.normalized.1 (expect_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _))
  have hnorm : (designatedCappedVariance A R b cap h)^(1/h : ℝ) ≤ B := calc
    _ ≤ (B^h)^(1/h : ℝ) := Real.rpow_le_rpow hnon (hvar h (by linarith)) (by positivity)
    _ = B := by rw [← Real.rpow_mul (by positivity : 0 ≤ B),mul_one_div_cancel (by linarith : h ≠ 0),Real.rpow_one]
  have hp := hvar 2 (by norm_num)
  rw [Real.rpow_two] at hp
  have hs := pow_le_pow_left₀ (Real.rpow_nonneg hnon _) hnorm 2
  unfold designatedRisk
  change _ + c*(designatedCappedVariance A R b cap h ^ (1/h : ℝ))^2 ≤ _
  dsimp only [B] at hp hs
  nlinarith only [hp,mul_le_mul_of_nonneg_left hs hc]


/-- The first completed group admits one signed cap whose loss is
bounded by the actual bad-pool probability times the clip width. -/
theorem designated_first_cap_from_greedy (A : CompletedOrderData m N n) (R : Row n) (b : ℕ)
    (g : OrderPair m N → ℤ) (hb : 0 < b) (hL : A.L < A.M)
    (c h : ℝ) (hc : 0 ≤ c) (hh : 2 ≤ h)
    (cert : ∀ π, g π ∈ Set.Icc (A.lo b) (A.hi b) ∧
      (A.test b (designatedCompletedPool A R b π (g π)) ∨ g π ≤ A.mid b)) :
    ∃ cap : AdjacentRankCap,
      (𝔼 π, (g π : ℝ)) ≤ designatedSignedMean A R b cap +
        2*b*A.M*designatedFailure A R b ∧
      designatedRisk A R b cap c h ≤ (1+c)*((b : ℝ)*(A.M+A.L))^2 := by
  let S := (univ : Finset (OrderPair m N))
  let w : OrderPair m N → ℝ := fun _ => (S.card : ℝ)⁻¹
  let lo := A.lo b
  let mid := A.mid b
  let hi := A.hi b
  have hsum (F : OrderPair m N → ℝ) : (∑ x ∈ S, w x*F x) = 𝔼 x, F x := by
    rw [Fintype.expect_eq_sum_div_card]
    simp only [w,S,card_univ,div_eq_mul_inv]
    rw [← mul_sum,mul_comm]
  have hfail : (∑ x ∈ S.filter (fun x => ¬A.test b (designatedCompletedPool A R b x mid)), w x) =
      designatedFailure A R b := by
    rw [sum_filter]
    have hf (x : OrderPair m N) :
        (if ¬A.test b (designatedCompletedPool A R b x mid) then w x else 0) =
          w x*(if ¬A.test b (designatedCompletedPool A R b x mid) then 1 else 0) := by
      split_ifs <;> simp
    simp only [hf,hsum,designatedFailure]
    exact expect_congr rfl (fun _ _ => by split_ifs <;> rfl)
  have hlo : lo < mid := by
    have ht : (A.L : ℤ) < A.M := by exact_mod_cast hL
    have hb : (0 : ℤ) < (b : ℤ) := by exact_mod_cast hb
    dsimp [lo,mid,CompletedOrderData.lo,CompletedOrderData.mid]
    push_cast at hb ⊢
    nlinarith only [mul_pos hb (sub_pos.mpr ht)]
  have hhi : mid ≤ hi := by
    have hb : (0 : ℤ) ≤ (b : ℤ) := by positivity
    have hb' := mul_nonneg hb (Int.natCast_nonneg A.L)
    dsimp [mid,hi,CompletedOrderData.mid,CompletedOrderData.hi]
    nlinarith only [hb']
  have hnorm : (∑ x ∈ S, w x) = 1 := by
    simpa only [mul_one,Fintype.expect_const] using hsum (fun _ => 1)
  obtain ⟨j,θ,hθ,hmean⟩ := signed_completed_merge_mean S w lo mid hi hlo hhi (designatedCompletedPool A R b)
    (A.test b) g (fun _ _ => by dsimp [w]; positivity) hnorm
    (fun x _ => (cert x).1) (fun x _ => (cert x).2)
    (∑ x ∈ S, w x*(g x : ℝ)) 0 0 0 0 A.K b (by simp)
  let cap : AdjacentRankCap := ⟨j,θ,hθ⟩
  have hB : ((encodeCutoff lo hi-1 : ℕ) : ℝ) ≤ 2*(b : ℝ)*A.M := by
    have hx := Int.toNat_of_nonneg (sub_nonneg.mpr (hlo.le.trans hhi))
    have hh : (((encodeCutoff lo hi-1 : ℕ) : ℤ)) ≤ 2*(b : ℤ)*A.M := by
      simp only [encodeCutoff,Nat.add_sub_cancel,hx]
      dsimp [hi,lo,CompletedOrderData.hi,CompletedOrderData.lo]
      have ht : (A.L : ℤ) ≤ A.M := by exact_mod_cast hL.le
      have h := mul_le_mul_of_nonneg_left ht (Int.natCast_nonneg b)
      push_cast at h ⊢
      nlinarith only [h]
    exact_mod_cast hh
  have hf : 0 ≤ designatedFailure A R b := by
    rw [← hfail]
    exact sum_nonneg fun _ _ => by dsimp [w]; positivity
  refine ⟨cap,?_,designated_risk_from_clip A R b cap c h hc hh⟩
  simp only [hfail,hsum,zero_mul,zero_div,add_zero] at hmean
  have h := hmean.trans (add_le_add_right (mul_le_mul_of_nonneg_right hB hf) _)
  simpa only [designatedSignedMean,designatedEncodedMean,designatedEncodedCutoff,
    designatedCompletedCutoff,cap,lo,hi,Nat.cast_add,Fintype.expect_eq_sum_div_card] using h

end WindowTree
