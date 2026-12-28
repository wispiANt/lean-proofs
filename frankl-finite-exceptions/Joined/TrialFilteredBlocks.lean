module

public import Joined.TrialOrderPreserves
public import Joined.TrialWithinBlock

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

private theorem block {γ : Type*} [DecidableEq γ] (R : Finset γ) (σ : Equiv.Perm ↥R)
      (π : Equiv.Perm γ) : R.map (π * Equiv.Perm.ofSubtype σ).toEmbedding = R.map π.toEmbedding := by
    apply eq_of_subset_of_card_le _ (by simp)
    intro x hx
    obtain ⟨u,hu,rfl⟩ := mem_map.mp hx
    refine mem_map.mpr ⟨Equiv.Perm.ofSubtype σ u,?_,rfl⟩
    rw [Equiv.Perm.ofSubtype_apply_of_mem σ hu]
    exact (σ ⟨u,hu⟩).property

theorem trial_filtered_blocks {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (s t : ℤ) (p : TrialOrders α β)
    (A : Finset α) (B : Finset β) (ha : A ⊆ trialFront α s) (hb : B ⊆ trialFront β t)
    (f : Finset α → Finset β → ℝ) :
    (𝔼 o ∈ trialOrdersAt α β s t, f (A.map (p*o).1.toEmbedding) (B.map (p*o).2.toEmbedding)) =
      𝔼 X ∈ powersetCard A.card ((trialFront α s).map p.1.toEmbedding),
        𝔼 Y ∈ powersetCard B.card ((trialFront β t).map p.2.toEmbedding), f X Y := by
  let S := trialFront α s
  let T := trialFront β t
  let O := trialOrdersAt α β s t
  let F (o : TrialOrders α β) := f (A.map (p*o).1.toEmbedding) (B.map (p*o).2.toEmbedding)
  let W := Equiv.Perm ↥S × Equiv.Perm ↥T
  let g (w : W) : TrialOrders α β := (Equiv.Perm.ofSubtype w.1,Equiv.Perm.ofSubtype w.2)
  have hm (w : W) (o : TrialOrders α β) (ho : o ∈ O) : o*g w ∈ O := by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    change S.map (o.1 * Equiv.Perm.ofSubtype w.1).toEmbedding = S ∧
      T.map (o.2 * Equiv.Perm.ofSubtype w.2).toEmbedding = T
    rw [block,block]
    exact (mem_filter.mp ho).2
  have inv (w : W) (o : TrialOrders α β) (_ : o ∈ O) : o*g w*g w⁻¹ = o := by
    rw [mul_assoc,show g w*g w⁻¹ = 1 by
      apply Prod.ext
      · change Equiv.Perm.ofSubtype w.1 * Equiv.Perm.ofSubtype (w.1)⁻¹ = 1
        simp
      · change Equiv.Perm.ofSubtype w.2 * Equiv.Perm.ofSubtype (w.2)⁻¹ = 1
        simp,mul_one]
  have hu (w : W) : (𝔼 o ∈ O, F o) = 𝔼 o ∈ O, F (o*g w) := by
    exact (expect_bij' (fun o _ => o*g w) (fun o _ => o*g w⁻¹)
      (hm w) (hm w⁻¹) (inv w) (by simpa using inv w⁻¹) (fun _ _ => rfl)).symm
  calc
    _ = 𝔼 w : W, 𝔼 o ∈ O, F (o*g w) :=
      (expect_const univ_nonempty _).symm.trans (expect_congr rfl fun w _ => hu w)
    _ = _ := by
      rw [expect_comm]
      refine Eq.trans (expect_congr rfl fun o ho => ?_) (expect_const (trial_order_preserves s t).1 _)
      obtain ⟨e₁,e₂⟩ := (trial_order_preserves s t).2 p o ho
      rw [← e₁,← e₂,← univ_product_univ,expect_product]
      simp only [F,g,← mul_assoc,Prod.fst_mul,Prod.snd_mul]
      simp_rw [trial_within_block T B hb]
      exact trial_within_block S A ha (p.1*o.1) (fun X => 𝔼 Y ∈ powersetCard B.card (T.map (p.2*o.2).toEmbedding), f X Y)

end Window.Pairs
