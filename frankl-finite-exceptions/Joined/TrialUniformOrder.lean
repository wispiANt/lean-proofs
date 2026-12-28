module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Tactic

@[expose] public section

open Finset
open scoped BigOperators

namespace Window.Pairs

theorem exists_block_permutation {α : Type*} [Fintype α] [DecidableEq α]
    (X Y : Finset α) (hXY : X.card = Y.card) :
    ∃ σ : Equiv.Perm α, X.map σ.toEmbedding = Y := by
  let e : X ≃ Y := Fintype.equivOfCardEq (by simpa using hXY)
  let ec : {x : α // x ∉ X} ≃ {y : α // y ∉ Y} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl]; simp [hXY])
  let σ : Equiv.Perm α := (Equiv.sumCompl (fun x => x ∈ X)).symm.trans
    ((Equiv.sumCongr e ec).trans (Equiv.sumCompl (fun y => y ∈ Y)))
  refine ⟨σ, ?_⟩
  have hσ (x : X) : σ x = (e x : α) := by
    change (Equiv.sumCompl (fun y => y ∈ Y))
      (Equiv.sumCongr e ec ((Equiv.sumCompl (fun z => z ∈ X)).symm x)) = _
    rw [Equiv.sumCompl_symm_apply_pos]
    exact Equiv.sumCompl_apply_inl (e x)
  ext y
  simp only [mem_map, Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hσ ⟨x, hx⟩ ▸ (e ⟨x, hx⟩).property
  · intro hy
    refine ⟨e.symm ⟨y,hy⟩, (e.symm ⟨y,hy⟩).property, ?_⟩
    rw [hσ, Equiv.apply_symm_apply]

/-- A uniform reverse-order block has the uniform slice marginal, at
every fixed size and for each fixed aggregate. -/
theorem trial_permutation_slice {α : Type*} [Fintype α] [DecidableEq α]
    (A : Finset α) (f : Finset α → ℝ) :
    (𝔼 π : Equiv.Perm α, f (A.map π.toEmbedding)) =
      𝔼 X ∈ powersetCard A.card (univ : Finset α), f X := by
  let S := powersetCard A.card (univ : Finset α)
  have hS : S.Nonempty := ⟨A, mem_powersetCard.mpr ⟨subset_univ _, rfl⟩⟩
  have horbit (X : Finset α) (hX : X ∈ S) :
      (𝔼 π : Equiv.Perm α, f (A.map π.toEmbedding)) =
        𝔼 π : Equiv.Perm α, f (X.map π.toEmbedding) := by
    obtain ⟨σ, hσ⟩ := exists_block_permutation X A ((mem_powersetCard.mp hX).2)
    refine Fintype.expect_equiv (Equiv.mulRight σ) _ _ fun π => ?_
    rw [← hσ, map_map]
    rfl
  have hperm (π : Equiv.Perm α) :
      (𝔼 X ∈ S, f (X.map π.toEmbedding)) = 𝔼 X ∈ S, f X := by
    have hmap : S.map (Finset.mapEmbedding π.toEmbedding).toEmbedding = S := by
      rw [← powersetCard_map]
      simp [S]
    calc
      _ = 𝔼 X ∈ S.map (Finset.mapEmbedding π.toEmbedding).toEmbedding, f X := by
        rw [expect_eq_sum_div_card, expect_eq_sum_div_card, card_map, sum_map]
        rfl
      _ = _ := by rw [hmap]
  calc
    _ = 𝔼 X ∈ S, 𝔼 π : Equiv.Perm α, f (A.map π.toEmbedding) :=
      (expect_const hS _).symm
    _ = 𝔼 X ∈ S, 𝔼 π : Equiv.Perm α, f (X.map π.toEmbedding) :=
      expect_congr rfl horbit
    _ = 𝔼 π : Equiv.Perm α, 𝔼 X ∈ S, f (X.map π.toEmbedding) := expect_comm _ _ _
    _ = _ := by simp only [hperm, expect_const univ_nonempty, S]

end Window.Pairs
