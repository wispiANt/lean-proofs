module

public import Joined.NodeDesignTransfer

@[expose] public section

open LastTools
open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

open scoped Pointwise in
theorem node_design_law {n : ℕ} (A M : Row n) (hM : M ⊆ A) (w : Fin n → ℝ)
    (f : Row n → ℝ) :
    (𝔼 π : Equiv.Perm (Fin n), (∏ x ∈ π • M, w x)*f (π • A)) /
      (𝔼 π : Equiv.Perm (Fin n), ∏ x ∈ π • M, w x) =
      LastTools.wmean univ w M.card (fun S =>
        LastTools.smean (univ \ S) (A.card-M.card) (fun D => f (S ∪ D))) := by
  have hB : A \ M ∈ Mᶜ.powersetCard (A.card-M.card) :=
    mem_powersetCard.mpr ⟨fun _ hx => mem_compl.mpr (mem_sdiff.mp hx).2,card_sdiff_of_subset hM⟩
  have h := designated_weighted_slot_disintegration M M M (A \ M)
    (Subset.refl _) (Subset.refl _) hB w f
  rw [sdiff_union_of_subset hM] at h
  have hc (π : Equiv.Perm (Fin n)) : π • Mᶜ = univ \ (π • M) := by
    rw [show Mᶜ = univ \ M by ext;simp,smul_finset_sdiff,smul_finset_univ]
  simp_rw [hc,union_comm _ (_ • M)] at h
  have hm : M ∈ slice n M.card := mem_powersetCard.mpr ⟨subset_univ _,rfl⟩
  rw [h,uniform_permuted_row hm (fun S => (∏ x ∈ S, w x)*
    (𝔼 U ∈ (univ \ S).powersetCard (A.card-M.card), f (S∪U))),
    uniform_permuted_row hm (fun S => ∏ x ∈ S, w x)]
  rw [expect_eq_sum_div_card,expect_eq_sum_div_card]
  exact div_div_div_cancel_right₀ (by exact_mod_cast
    (show (slice n M.card).Nonempty from ⟨M,hm⟩).card_ne_zero :
    ((slice n M.card).card:ℝ) ≠ 0) _ _

end Window.Pairs
