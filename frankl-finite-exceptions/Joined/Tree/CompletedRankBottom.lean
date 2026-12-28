module

public import Joined.Tree.CompletedRankBounds

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowTree

attribute [local instance] Classical.propDecidable

variable {m N n : ℕ}

/-- The automatic bottom has survival one for either private cap. -/
theorem completed_capped_bottom_survival (A : CompletedOrderData m N n) (b : ℕ)
    (cap : AdjacentRankCap) : A.cappedSurvival b cap (A.lo b) = 1 := by
  simp only [CompletedOrderData.cappedSurvival, (completed_capped_block_bounds A b cap _ _ 0 0).1,
    ite_true,Fintype.expect_const,mul_one,(cap_coin_normalized cap.weight cap.normalized).2]

/-- A marginal of the shared experiment uses only its own cap coin. -/
theorem completed_capped_survival_paired (A : CompletedOrderData m N n) (a b : ℕ)
    (cap₁ cap₂ : AdjacentRankCap) (z w : ℤ) :
    (∑ p : GreedyOrderPair m N, if z ≤ A.cappedBlock a cap₁ p.1.1 p.2 0 0
        then pairedCapWeight cap₁.weight cap₂.weight p else 0) = A.cappedSurvival a cap₁ z ∧
      (∑ p : GreedyOrderPair m N, if w ≤ A.cappedBlock b cap₂ p.1.2 p.2 0 0
        then pairedCapWeight cap₁.weight cap₂.weight p else 0) = A.cappedSurvival b cap₂ w := by
  constructor
  · simp_rw [show ∀ (p : GreedyOrderPair m N),
      (if z ≤ A.cappedBlock a cap₁ p.1.1 p.2 0 0 then pairedCapWeight cap₁.weight cap₂.weight p else 0) =
        pairedCapWeight cap₁.weight cap₂.weight p*(if z ≤ A.cappedBlock a cap₁ p.1.1 p.2 0 0
          then (1 : ℝ) else 0) from fun p => by split <;> simp, pairedCapWeight_expect]
    unfold CompletedOrderData.cappedSurvival
    simp only [Fintype.sum_bool,capCoinWeight,Bool.false_eq_true,ite_false,ite_true]
    ring
  · simp_rw [show ∀ (p : GreedyOrderPair m N),
      (if w ≤ A.cappedBlock b cap₂ p.1.2 p.2 0 0 then pairedCapWeight cap₁.weight cap₂.weight p else 0) =
        pairedCapWeight cap₁.weight cap₂.weight p*(if w ≤ A.cappedBlock b cap₂ p.1.2 p.2 0 0
          then (1 : ℝ) else 0) from fun p => by split <;> simp, pairedCapWeight_expect]
    unfold CompletedOrderData.cappedSurvival
    simp only [Fintype.sum_bool,capCoinWeight,Bool.false_eq_true,ite_false,ite_true]
    ring

theorem completed_joint_second_bottom (A : CompletedOrderData m N n) (a b : ℕ)
    (cap₁ cap₂ : AdjacentRankCap) (t z : ℤ) :
    A.cappedJoint a b cap₁ cap₂ t z (A.lo b) = A.cappedSurvival a cap₁ z := by
  simp only [CompletedOrderData.cappedJoint,(completed_capped_block_bounds A b cap₂ _ _ _ _).1,and_true]
  exact (completed_capped_survival_paired A a b cap₁ cap₂ z (A.lo b)).1

/-- At the first bottom rank the second start is deterministic, so its
joint survival is exactly its baseline marginal. -/
theorem completed_joint_first_bottom {r a b : ℕ} (A : CompletedOrderData m N n)
    (hd : Disjoint (univ.map A.inside) (univ.map A.outside))
    (hsep : ∀ x ∈ univ.map A.inside, ∀ y ∈ univ.map A.outside, x < y)
    (hD : Shifted A.family)
    (hrows : 5*(a+b) ≤ 3*r) (hLM : A.L ≤ A.M) (hMK : 8*A.M ≤ A.K) (hMg : 8*A.M ≤ A.g)
    (hI : r*A.K ≤ m) (hO : 4*(r*A.g) ≤ 5*N)
    (cap₁ cap₂ : AdjacentRankCap) (w : ℤ) (hw : w ∈ Icc (A.lo b) (A.hi b)) :
    A.cappedJoint a b cap₁ cap₂ (A.lo a) (A.lo a) w = A.cappedSurvival b cap₂ w := by
  obtain ⟨_,fit₀,fit⟩ := completed_capped_room A hrows hLM hMK hMg hI hO
  let s := (((a*A.K : ℕ) : ℤ)+A.lo a).toNat
  let u := (((a*A.g : ℕ) : ℤ)-A.lo a).toNat
  have hf := fit (A.lo a) (mem_Icc.mpr ⟨le_rfl,completed_clip_ordered A a⟩)
  have hm (c : Bool) := completed_capped_block_marginal A b cap₂ c s u w hw
    (by
      intro t ht
      have h := hf t (mem_Icc.mpr ⟨(mem_Ioc.mp ht).1.le,(mem_Ioc.mp ht).2⟩)
      change 0 ≤ ((b*A.K : ℕ) : ℤ)+t ∧ (s : ℤ)+((b*A.K : ℕ) : ℤ)+t ≤ m ∧
        0 ≤ ((b*A.g : ℕ) : ℤ)-t ∧ (u : ℤ)+((b*A.g : ℕ) : ℤ)-t ≤ N at h
      obtain ⟨hi,hi',ho,ho'⟩ := h
      constructor
      · apply Int.ofNat_le.mp
        rw [Nat.cast_add,Int.toNat_of_nonneg hi]
        omega
      · apply Int.ofNat_le.mp
        rw [Nat.cast_add,Int.toNat_of_nonneg ho]
        omega)
    (by
      intro π s' u' hs
      rcases hs with h | h
      · cases Prod.mk.inj h with
        | intro hi ho =>
          subst s'
          subst u'
          exact completed_capped_nesting A hd hsep hD π b s u hf
      · cases Prod.mk.inj h with
        | intro hi ho =>
          subst s'
          subst u'
          exact completed_capped_nesting A hd hsep hD π b 0 0 fit₀)
  unfold CompletedOrderData.cappedJoint
  simp only [(completed_capped_block_bounds A a cap₁ _ _ 0 0).1,true_and]
  change (∑ p : GreedyOrderPair m N, if w ≤ A.cappedBlock b cap₂ p.1.2 p.2 s u
    then pairedCapWeight cap₁.weight cap₂.weight p else 0) = _
  simp_rw [show ∀ (p : GreedyOrderPair m N),
    (if w ≤ A.cappedBlock b cap₂ p.1.2 p.2 s u then pairedCapWeight cap₁.weight cap₂.weight p else 0) =
      pairedCapWeight cap₁.weight cap₂.weight p*(if w ≤ A.cappedBlock b cap₂ p.1.2 p.2 s u
        then (1 : ℝ) else 0) from fun p => by split <;> simp, pairedCapWeight_expect, hm]
  unfold CompletedOrderData.cappedSurvival
  simp only [mul_assoc]
  simp_rw [← mul_sum]
  rw [← sum_mul,(cap_coin_normalized cap₁.weight cap₁.normalized).2,one_mul]

end WindowTree
