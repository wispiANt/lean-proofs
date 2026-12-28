module

public import Joined.WindowMerge.ReorderedPool

@[expose] public section

open MeasureTheory
open scoped BigOperators
set_option synthInstance.maxSize 256
namespace WindowMerge
noncomputable section
attribute [local instance] startLettersMeasurable startLettersSingleton
attribute [local instance 10000] IsStrictOrderedRing.toCharZero

variable {K₁ K₂ : ℕ} {I₁ I₂ O₁ O₂ Z Λ : Type*}
variable [Fintype I₁] [Fintype I₂] [Fintype O₁] [Fintype O₂] [Fintype Z] [Fintype Λ]
variable [DecidableEq I₁] [DecidableEq I₂] [DecidableEq O₁] [DecidableEq O₂]
variable [DecidableEq Z] [DecidableEq Λ]

private def swap_children (U V W : Type*) : V ⊕ (U ⊕ W) ≃ U ⊕ (V ⊕ W) where
  toFun
    | .inl x => .inr (.inl x)
    | .inr (.inl x) => .inl x
    | .inr (.inr x) => .inr (.inr x)
  invFun
    | .inl x => .inr (.inl x)
    | .inr (.inl x) => .inl x
    | .inr (.inr x) => .inr (.inr x)
  left_inv := by rintro (x|x|x) <;> rfl
  right_inv := by rintro (x|x|x) <;> rfl

set_option maxHeartbeats 900000 in
theorem chronological_child_marginals {K : ℕ} {I O : Type*}
    [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O]
    (v : Λ → ℝ) (κ L R z l : ℝ)
    (F : Finset Λ → ℝ)
    (a : ℕ → Fin K₁ ⊕ I₁) (b : ℕ → Fin K₂ ⊕ I₂) (o : ℕ → ReservoirOutside K₁ K₂ O₁ O₂ Z)
    (ha : Set.InjOn a (Finset.range ⌊l+l⌋₊ : Set ℕ))
    (hb : Set.InjOn b (Finset.range ⌊l+l⌋₊ : Set ℕ))
    (ho : Set.InjOn o (Finset.range ⌊l+l⌋₊ : Set ℕ))
    (hl : 0 < l) (hκ : 0 ≤ κ)
    (hL : L ≤ 0) (hR : 0 ≤ R) (hz₁ : L ≤ z) (hz₂ : z ≤ R)
    (hK : ⌊l+l⌋₊ ≤ K)
    (hu : ∀ x y z : Λ, 0 ≤
      1-κ*R*(max (v x-v y) 0+max (v y-v z) 0)-
        κ*(-L)*(max (v y-v x) 0+max (v z-v y) 0)) :
    let U := Fin K₁ ⊕ I₁
    let V := Fin K₂ ⊕ I₂
    let W := ReservoirOutside K₁ K₂ O₁ O₂ Z
    let m := tiltedPoolExpect (K := K) (I := I) (O := O) v l (-l*κ*z) F
    (Fintype.card (Fin K ⊕ I) = Fintype.card U →
      Fintype.card (Fin K ⊕ O) = Fintype.card (V ⊕ W) →
      chronologicalSharedPoolTest v κ L R z 0 l F (fun _ => 1) a b o ha hb ho = m) ∧
    (Fintype.card (Fin K ⊕ I) = Fintype.card V →
      Fintype.card (Fin K ⊕ O) = Fintype.card (U ⊕ W) →
      chronologicalSharedPoolTest v κ L R 0 z l (fun _ => 1) F a b o ha hb ho = m) := by
  intro U V W m
  constructor
  · intro hU hVW
    rw [chronological_shared_pool_polynomial v κ L R z 0 l _ _ a b o ha hb ho hl hκ
      hz₁ hz₂ (by simpa using hz₁) (by simpa using hz₂) hu]
    have hO : Set.InjOn (fun j => (Sum.inr (o j) : V ⊕ W)) (Finset.range ⌊l+l⌋₊ : Set ℕ) :=
      fun _ hi _ hj he => ho hi hj (Sum.inr.inj he)
    refine Eq.trans ?_ (reordered_pool_expectation (Equiv.refl (U ⊕ (V ⊕ W))) v F a _
      l (-l*κ*z) ha hO hU hVW hK)
    unfold sharedReservoirPoolTest
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Fintype.expect_eq_sum_div_card]
    simp only [jointOrderedAverage,reservoirMergeTest,Finset.prod_apply,Pi.add_apply,
      Pi.one_apply,Pi.smul_apply,smul_eq_mul,mul_zero,zero_div,zero_mul,add_zero,mul_one]
    rfl
  · intro hV hUW
    rw [chronological_shared_pool_polynomial v κ L R 0 z l _ _ a b o ha hb ho hl hκ
      hL hR (by simpa using hz₁) (by simpa using hz₂) hu]
    have hO : Set.InjOn (fun j => (Sum.inr (o j) : U ⊕ W)) (Finset.range ⌊l+l⌋₊ : Set ℕ) :=
      fun _ hi _ hj he => ho hi hj (Sum.inr.inj he)
    refine Eq.trans ?_ (reordered_pool_expectation (swap_children U V W) v F b _
      l (-l*κ*z) hb hO hV hUW hK)
    unfold sharedReservoirPoolTest
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Fintype.expect_eq_sum_div_card]
    simp only [jointOrderedAverage,reservoirMergeTest,Finset.prod_apply,Pi.add_apply,
      Pi.one_apply,Pi.smul_apply,smul_eq_mul,mul_zero,zero_div,zero_mul,add_zero,one_mul]
    rfl

end
end WindowMerge
