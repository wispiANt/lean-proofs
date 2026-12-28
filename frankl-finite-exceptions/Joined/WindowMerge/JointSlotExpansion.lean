module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Joined.WindowMerge.JointPoissonCutoff

@[expose] public section

open scoped BigOperators

namespace WindowMerge

/-- In a shared-slot experiment each factor contributes either one
mark of the first kind, one of the second kind, or an unmarked
position. The two sets of marked positions are disjoint. -/
theorem joint_slot_product_expand {ι R : Type*} [DecidableEq ι] [CommSemiring R]
    (s : Finset ι) (f g : ι → R) :
    (∏ i ∈ s, (1+f i+g i)) =
      ∑ A ∈ s.powerset, ∑ B ∈ (s \ A).powerset, (∏ i ∈ A, f i)*(∏ i ∈ B, g i) := by
  simp_rw [show ∀ i, 1+f i+g i = f i+(1+g i) by intro i; ac_rfl]
  rw [Finset.prod_add]
  exact Finset.sum_congr rfl fun A _ => by
    rw [Finset.prod_one_add, Finset.mul_sum]

private theorem joint_slot_inner_average {Ω : Type*}
    (expect : (Ω → ℝ) →ₗ[ℝ] ℝ) (f g : ℕ → Ω → ℝ) (s A : Finset ℕ)
    (hA : A ⊆ s) (h : ℕ → ℕ → ℝ)
    (hex : ∀ C ⊆ s, ∀ D ⊆ s \ C,
      expect ((∏ i ∈ C, f i)*(∏ i ∈ D, g i)) = h C.card D.card) :
    (∑ B ∈ (s \ A).powerset, expect ((∏ i ∈ A, f i)*(∏ i ∈ B, g i))) =
      ∑ k ∈ Finset.range (s.card-A.card+1), ((s.card-A.card).choose k:ℝ)*h A.card k := by
  rw [Finset.powerset_card_biUnion,
    Finset.sum_biUnion ((s \ A).pairwise_disjoint_powersetCard.set_pairwise _),
    Finset.card_sdiff_of_subset hA]
  refine Finset.sum_congr rfl fun k _ => ?_
  calc
    _ = ∑ B ∈ (s \ A).powersetCard k, h A.card k := by
      refine Finset.sum_congr rfl fun B hB => ?_
      obtain ⟨hsub,hcard⟩ := Finset.mem_powersetCard.1 hB
      rw [hex A hA B hsub,hcard]
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_powersetCard,Finset.card_sdiff_of_subset hA,nsmul_eq_mul]

/-- Grouping a two-kind shared-slot product by the two degrees
gives the exact multinomial sampling coefficient. Exchangeability
can be imposed only after averaging the test. -/
theorem joint_slot_product_expectation {Ω : Type*}
    (expect : (Ω → ℝ) →ₗ[ℝ] ℝ) (f g : ℕ → Ω → ℝ) (n : ℕ) (h : ℕ → ℕ → ℝ)
    (hex : ∀ A ⊆ Finset.range n, ∀ B ⊆ (Finset.range n) \ A,
      expect ((∏ i ∈ A, f i)*(∏ i ∈ B, g i)) = h A.card B.card) :
    expect (∏ i ∈ Finset.range n, (1+f i+g i)) =
      ∑ j ∈ Finset.range (n+1), (n.choose j:ℝ)*
        (∑ k ∈ Finset.range (n-j+1), ((n-j).choose k:ℝ)*h j k) := by
  rw [joint_slot_product_expand,map_sum,Finset.powerset_card_biUnion,
    Finset.sum_biUnion ((Finset.range n).pairwise_disjoint_powersetCard.set_pairwise _),Finset.card_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  calc
    _ = ∑ A ∈ (Finset.range n).powersetCard j,
        ∑ k ∈ Finset.range (n-j+1), ((n-j).choose k:ℝ)*h j k := by
      refine Finset.sum_congr rfl fun A hA => ?_
      obtain ⟨hsub,hcard⟩ := Finset.mem_powersetCard.1 hA
      rw [map_sum,joint_slot_inner_average expect f g (Finset.range n) A hsub h hex,Finset.card_range,hcard]
    _ = _ := by simp only [Finset.sum_const,Finset.card_powersetCard,Finset.card_range,nsmul_eq_mul]

end WindowMerge
