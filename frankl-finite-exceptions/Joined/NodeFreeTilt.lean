module

public import Joined.NodeTiltTransfer
public import Joined.Tree.DesignatedSlotDisintegration

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

open scoped Pointwise in
theorem node_free_tilt {m N k l j i j' i' : ℕ}
    (A M R B : Row m) (D T Q C : Row N)
    (hM : M ⊆ A) (hR : R ⊆ A) (hB : B ∈ Aᶜ.powersetCard k)
    (hT : T ⊆ D) (hQ : Q ⊆ D) (hC : C ∈ Dᶜ.powersetCard l)
    (h₁ : M.card = j+i) (h₂ : (M ∩ R).card = i)
    (h₃ : T.card = j'+i') (h₄ : (T ∩ Q).card = i')
    (w : Fin m → ℝ) (v : Fin N → ℝ) (X Y : ℝ)
    (hx : NodeTiltBound (k+R.card) j i w X) (hy : NodeTiltBound (l+Q.card) j' i' v Y)
    (f : RowPair m N → ℝ) (hf : ∀ x, f x = 0 ∨ f x = 1) (p : ℝ)
    (hp : (𝔼 Z ∈ productSlice m N (k+R.card) (l+Q.card), f Z) ≤ p) :
    let F (π : Equiv.Perm (Fin m)) := ∏ x ∈ π • M, w x
    let G (ρ : Equiv.Perm (Fin N)) := ∏ y ∈ ρ • T, v y
    let a := (𝔼 π, 𝔼 ρ, F π*G ρ*
      (𝔼 U ∈ (π • Aᶜ).powersetCard k, 𝔼 V ∈ (ρ • Dᶜ).powersetCard l, f (U∪π • R,V∪ρ • Q))) /
      ((𝔼 π, F π)*(𝔼 ρ, G ρ))
    a ≤ p+Real.sqrt p*Real.sqrt (Real.exp (X+Y)-1) ∧
      (p ≤ 1 → a ≤ 2*Real.sqrt p*Real.exp ((X+Y)/2)) := by
  intro F G a
  have aux {n k : ℕ} (A M R B : Row n) (hM : M ⊆ A) (hR : R ⊆ A)
      (hB : B ∈ Aᶜ.powersetCard k) :
      B ∪ R ∈ slice n (k+R.card) ∧ (M ∩ (B∪R)).card = (M ∩ R).card := by
    have hd : Disjoint B A := disjoint_left.mpr fun x hx =>
      mem_compl.mp ((mem_powersetCard.mp hB).1 hx)
    refine ⟨mem_powersetCard.mpr ⟨subset_univ _,?_⟩,?_⟩
    · rw [card_union_of_disjoint (hd.mono_right hR),(mem_powersetCard.mp hB).2]
    · rw [inter_union_distrib_left,disjoint_iff_inter_eq_empty.mp (hd.symm.mono_left hM),empty_union]
  obtain ⟨hU,hi⟩ := aux A M R B hM hR hB
  obtain ⟨hV,hj⟩ := aux D T Q C hT hQ hC
  have h := node_tilt_transfer M (B∪R) T (C∪Q) (mem_powersetCard.mpr ⟨subset_univ _,h₁⟩)
    hU (hi.trans h₂) (mem_powersetCard.mpr ⟨subset_univ _,h₃⟩) hV (hj.trans h₄) w v X Y hx hy f hf p hp
  have he := designated_product_slot_disintegration A M R B D T Q C hM hR hB hT hQ hC w v
    (fun X Y => f (X,Y))
  dsimp only at he h
  rw [he] at h
  exact h

end Window.Pairs
