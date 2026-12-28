module

public import Joined.NodeLeafSplit
public import Joined.NodeSlotImage

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

open scoped Pointwise in
theorem node_leaf_pools {m N n r s k l g : ℕ}
    (φ : Fin m ↪ Fin n) (ψ : Fin N ↪ Fin n) (I : Row n)
    (hφ : univ.map φ = I) (hψ : univ.map ψ = Iᶜ)
    (A : Row m) (label : Fin s ↪ Fin N)
    (σ : Equiv.Perm (Fin m) → Fin k ↪ Fin n) (τ : Equiv.Perm (Fin N) → Fin l ↪ Fin n)
    (hσ : ∀ π, univ.map (σ π) = (π • Aᶜ).map φ)
    (hτ : ∀ ρ, univ.map (τ ρ) = (ρ • (univ.map label)ᶜ).map ψ)
    (Y₁ Y₂ U : Finset ℕ) (hd : Disjoint Y₁ Y₂) (hr : 0 < r)
    (ha : r ≤ 3*Y₁.card) (hb : r ≤ 3*Y₂.card) (hu : U ⊆ Y₁ ∨ U ⊆ Y₂)
    (W : ℝ) (hw : A.card ≤ r*W) (hs : s ≤ r*W)
    (hslot : ∀ b : ℕ, r ≤ 3*b → 4*(s/b+1) ≤ g ∧ (↑(s/b+1:ℕ):ℝ) ≤ W) :
    let Q := nodeRecipients label Y₁ Y₂
    let Ω := Equiv.Perm (Fin m) × Equiv.Perm (Fin N)
    let R (V : Finset ℕ) (x : Ω) := (x.2 • Q V).map ψ
    NodeLeafPools (fun x : Ω => σ x.1) (fun x => τ x.2) I R U (fun i => (Q {i}).card) g r W := by
  intro Q Ω R
  have h₁ : 0 < Y₁.card := by omega
  have h₂ : 0 < Y₂.card := by omega
  have hsub := (node_recipients label Y₁ Y₂ hd h₁ h₂).2.2.1
  have alloc (V : Finset ℕ) (hv : V ⊆ U) :=
    node_allocation label Y₁ Y₂ hd h₁ h₂ (hslot _ ha).1 (hslot _ hb).1
      V (hu.imp (Subset.trans hv) (Subset.trans hv))
  refine ⟨?_,?_,?_⟩
  · intro i hi
    obtain ⟨hz,_,C,_,hc,_,_,hsize,_⟩ := alloc {i} (singleton_subset_iff.mpr hi)
    simp only [card_singleton,one_mul] at hz hsize
    have hc' : r ≤ 3*C.card := by rcases hc with rfl|rfl <;> assumption
    exact ⟨hz,le_trans (by exact_mod_cast hsize) (hslot _ hc').2,
      fun x => (node_slot_image ψ x.2 (Q {i}) ∅).1⟩
  · intro x
    have hin : univ.map (σ x.1) ⊆ I := by
      rw [hσ,← hφ]; exact map_subset_map.mpr (subset_univ _)
    have hout : univ.map (τ x.2) ⊆ Iᶜ := by
      rw [hτ,← hψ]; exact map_subset_map.mpr (subset_univ _)
    have hd' : Disjoint (univ.map ψ) I := by rw [hψ]; exact disjoint_compl_left
    have hF : Disjoint (R U x) I := hd'.mono_left (map_subset_map.mpr (subset_univ _))
    refine ⟨hin,disjoint_union_left.mpr ⟨disjoint_compl_left.mono_left hout,hF⟩,
      disjoint_union_left.mpr ⟨hF.symm.mono_left hin,?_⟩,?_,?_,?_⟩
    · rw [hτ]; exact (node_slot_image ψ x.2 _ _).2.2.1
        (disjoint_compl_left.mono_right (hsub U))
    · rw [card_sdiff_of_subset hin,hσ,← hφ,card_map,card_map,card_smul_finset,
        card_compl,show (univ : Row m).card - (Fintype.card (Fin m) - A.card) = A.card by
          rw [card_univ]; exact Nat.sub_sub_self (card_le_univ A)]
      exact hw
    · rw [card_sdiff_of_subset hout,hτ,← hψ,card_map,card_map,card_smul_finset,
        card_compl,card_univ,Nat.sub_sub_self (card_le_univ (univ.map label)),card_map,
        card_univ,Fintype.card_fin]
      exact hs
    · unfold R; rw [card_map,card_smul_finset]; exact (alloc U Subset.rfl).1
  · intro V hv B C hbc he x
    obtain ⟨heq,hdis⟩ := (alloc V hv).2.1 B C hbc he
    have hm := node_slot_image ψ x.2 (Q B) (Q C)
    refine ⟨?_,hm.2.2.1 hdis⟩
    unfold R
    rw [show Q V = _ from heq]
    exact hm.2.1

end Window.Pairs
