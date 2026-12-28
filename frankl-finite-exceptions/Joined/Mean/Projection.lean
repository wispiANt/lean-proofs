module

public import Mathlib.Algebra.Group.Action.Pointwise.Finset
public import Joined.Tree.Cells
public import Joined.Tree.SliceLikelihood
public import Joined.Window.Defs

@[expose] public section

/-! §33.1, the likelihood of one observed row. A design permutation is weighted by the marks
`ρ • T`. For a statistic of the row chain, which is unchanged when labels are permuted inside
a cell, the weight may be replaced by the elementary sum of the cell. -/

open Finset Window WindowTree LastTools
open scoped BigOperators Pointwise

namespace WindowMean

/-- Two sets of the same size in a cell are exchanged by a permutation of the cell. -/
theorem exists_cell_perm {α : Type*} [DecidableEq α] [Fintype α] {S X Y : Finset α}
    (hX : X ⊆ S) (hY : Y ⊆ S) (h : X.card = Y.card) :
    ∃ g : Equiv.Perm α, (∀ x ∉ S, g x = x) ∧ g • X = Y := by
  classical
  let p : S → Prop := fun x => x.1 ∈ X
  let q : S → Prop := fun x => x.1 ∈ Y
  let e₁ : {x : S // p x} ≃ X := ⟨fun x => ⟨x.1.1,x.2⟩,fun x => ⟨⟨x.1,hX x.2⟩,x.2⟩,
    fun _ => rfl,fun _ => rfl⟩
  let e₂ : {x : S // q x} ≃ Y := ⟨fun x => ⟨x.1.1,x.2⟩,fun x => ⟨⟨x.1,hY x.2⟩,x.2⟩,
    fun _ => rfl,fun _ => rfl⟩
  let e : {x : S // p x} ≃ {x : S // q x} := e₁.trans ((Finset.equivOfCardEq h).trans e₂.symm)
  let g : Equiv.Perm S := e.extendSubtype
  have hfix : ∀ x ∉ S, (Equiv.Perm.ofSubtype g) x = x := fun x hx =>
    Equiv.Perm.ofSubtype_apply_of_not_mem g hx
  refine ⟨Equiv.Perm.ofSubtype g,hfix,?_⟩
  refine Finset.eq_of_subset_of_card_le ?_ (by rw [card_smul_finset,h])
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_smul_finset.mp hy
  have hs : (Equiv.Perm.ofSubtype g) x = g ⟨x,hX hx⟩ :=
    Equiv.Perm.ofSubtype_apply_of_mem g (hX hx)
  change (Equiv.Perm.ofSubtype g) x ∈ Y
  rw [hs]
  exact e.extendSubtype_mem ⟨x,hX hx⟩ hx

/-- The statistic does not see the order inside the cell `S`. -/
def CellFree {n : ℕ} (S : Row n) (f : Equiv.Perm (Fin n) → ℝ) : Prop :=
  ∀ g : Equiv.Perm (Fin n), (∀ x ∉ S, g x = x) → ∀ ρ, f (ρ * g) = f ρ

theorem CellFree.mul {n : ℕ} {S : Row n} {f h : Equiv.Perm (Fin n) → ℝ} (hf : CellFree S f)
    (hh : CellFree S h) : CellFree S fun ρ => f ρ * h ρ := fun g hg ρ => by
  change f (ρ*g) * h (ρ*g) = _
  rw [hf g hg,hh g hg]

/-- A statistic of an image set is free of a cell which lies inside or outside the set. -/
theorem cellFree_smul {n : ℕ} {S Y : Row n} (h : S ⊆ Y ∨ Disjoint S Y) (F : Row n → ℝ) :
    CellFree S fun ρ : Equiv.Perm (Fin n) => F (ρ • Y) := by
  intro g hg ρ
  have : g • Y = Y := by
    refine Finset.eq_of_subset_of_card_le (fun y hy => ?_) (by rw [card_smul_finset])
    obtain ⟨x,hx,rfl⟩ := mem_smul_finset.mp hy
    change g x ∈ Y
    by_cases hxs : x ∈ S
    · rcases h with h|h
      · apply h
        by_contra hn
        have h' := g.injective (hg _ hn)
        rw [h'] at hn
        exact hn hxs
      · exact absurd hx (disjoint_left.mp h hxs)
    · rwa [hg x hxs]
  change F ((ρ*g) • Y) = _
  rw [mul_smul,this]

theorem es_smul {n : ℕ} (S : Row n) (v : Fin n → ℝ) (i : ℕ) (ρ : Equiv.Perm (Fin n)) :
    es (ρ • S) v i = ∑ X ∈ S.powersetCard i, ∏ x ∈ ρ • X, v x := by
  have h : (ρ • S).powersetCard i = (S.powersetCard i).image fun X => ρ • X := by
    ext Y
    simp only [mem_powersetCard,mem_image]
    constructor
    · rintro ⟨h₁,h₂⟩
      refine ⟨ρ⁻¹ • Y,⟨?_,by rw [card_smul_finset,h₂]⟩,smul_inv_smul _ _⟩
      rw [← smul_finset_subset_smul_finset_iff (a := ρ),smul_inv_smul]
      exact h₁
    · rintro ⟨X,⟨h₁,h₂⟩,rfl⟩
      exact ⟨smul_finset_subset_smul_finset h₁,by rw [card_smul_finset,h₂]⟩
  unfold es
  rw [h,sum_image fun X _ Y _ h => MulAction.injective ρ h]

/-- The weight of the marks in one cell, averaged over the cell. -/
theorem cell_average {n : ℕ} (S T : Row n) (hT : T ⊆ S) (v : Fin n → ℝ)
    (h : Equiv.Perm (Fin n) → ℝ) (hh : CellFree S h) :
    (𝔼 ρ : Equiv.Perm (Fin n), (∏ x ∈ ρ • T, v x) * h ρ) =
      𝔼 ρ : Equiv.Perm (Fin n), es (ρ • S) v T.card / (S.card.choose T.card) * h ρ := by
  have hx (X) (hX : X ∈ S.powersetCard T.card) :
      (𝔼 ρ : Equiv.Perm (Fin n), (∏ x ∈ ρ • X, v x) * h ρ) =
        𝔼 ρ : Equiv.Perm (Fin n), (∏ x ∈ ρ • T, v x) * h ρ := by
    obtain ⟨g,hg,he⟩ := exists_cell_perm hT (mem_powersetCard.mp hX).1 (mem_powersetCard.mp hX).2.symm
    refine (Fintype.expect_equiv (Equiv.mulRight g) _ _ fun ρ => ?_)
    simp only [Equiv.coe_mulRight]
    rw [hh g hg,mul_smul,he]
  have hc : (S.powersetCard T.card).Nonempty := powersetCard_nonempty.mpr (card_le_card hT)
  rw [← expect_const hc (𝔼 ρ : Equiv.Perm (Fin n), (∏ x ∈ ρ • T, v x) * h ρ),
    ← expect_congr rfl hx,expect_comm]
  refine expect_congr rfl fun ρ _ => ?_
  rw [← expect_mul,es_smul,expect_eq_sum_div_card,card_powersetCard]

end WindowMean
