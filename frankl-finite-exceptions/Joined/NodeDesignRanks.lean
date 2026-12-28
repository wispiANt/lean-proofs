module

public import Joined.NodeDesignTransfer
public import Joined.NodeOffsetSizes

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

open scoped Pointwise in
theorem node_design_ranks {a b m N n : ℕ} (φ : Fin m ↪ Fin n) (ψ : Fin N ↪ Fin n)
    (A M : Row m) (D T : Row N) (ha : Aᶜ.card = a) (hb : Dᶜ.card = b)
    (hM : M ⊆ A) (hT : T ⊆ D) (w : Fin m → ℝ) (v : Fin N → ℝ)
    (hw : ∀ x, 0 < w x) (hv : ∀ x, 0 < v x) :
    let F (π : Equiv.Perm (Fin m)) := ∏ x ∈ π • M, w x
    let G (ρ : Equiv.Perm (Fin N)) := ∏ y ∈ ρ • T, v y
    ∃ (σ : Equiv.Perm (Fin m) → Fin a ↪ Fin n) (τ : Equiv.Perm (Fin N) → Fin b ↪ Fin n),
      (∀ π ρ, StrictMono (σ π) ∧ StrictMono (τ ρ) ∧
        univ.map (σ π) = (π • Aᶜ).map φ ∧ univ.map (τ ρ) = (ρ • Dᶜ).map ψ ∧
        ∀ Q ⊆ D, Disjoint (univ.map (τ ρ)) ((ρ • Q).map ψ)) ∧
      ∀ (Q : Row N), Q ⊆ D → ∀ (K g L r j t : ℕ), L ≤ K → L ≤ g →
        r*(K+L) ≤ a → r*(g+L) ≤ b → Q.card ≤ r*(g-L) →
        T.card = j+t → (T ∩ Q).card = t → ∀ (X Y : ℝ),
        (∀ k, r*(K-L) ≤ k → k ≤ r*(K+L) → NodeTiltBound k M.card 0 w X) →
        (∀ l, r*(g-L) ≤ l → l ≤ r*(g+L) → NodeTiltBound l j t v Y) →
        ∀ i ∈ Icc (-(L:ℤ)) L, ∀ f : Row n → ℝ, (∀ x, f x = 0 ∨ f x = 1) →
        let k := ((K:ℤ)+i).toNat
        let l := ((g:ℤ)-i).toNat
        let p := 𝔼 Z ∈ productSlice m N (r*k) (r*l), f (embedParts φ ψ Z)
        let z := ∑ x, nodeDesignMass F G x *
          nodePoolMean (σ x.1) (τ x.2) ((x.2 • Q).map ψ) K g r i f
        0 ≤ p ∧ p ≤ 1 ∧ z ≤ p+Real.sqrt p*Real.sqrt (Real.exp (X+Y)-1) ∧
          z ≤ 2*Real.sqrt p*Real.exp ((X+Y)/2) := by
  intro F G
  obtain ⟨σ,τ,hord,h⟩ := node_design_transfer φ ψ A M D T ha hb hM hT w v hw hv
  refine ⟨σ,τ,hord,?_⟩
  intro Q hQ K g L r j t hk hg hK hG he h₁ h₂ X Y hx hy i hi f hf k l p z
  obtain ⟨_,hk₀,hk₁,hl₀,hl₁,_,hk',hl',ha',hb'⟩ := node_offset_sizes i hi hk hg hK hG he
  have hu := h Q hQ _ _ j t ha' hb' h₁ h₂ X Y
    (by rw [hk'];exact hx _ (Nat.mul_le_mul_left r hk₀) (Nat.mul_le_mul_left r hk₁))
    (by rw [hl'];exact hy _ (Nat.mul_le_mul_left r hl₀) (Nat.mul_le_mul_left r hl₁)) f hf
  dsimp only at hu
  rw [hk',hl'] at hu
  unfold z p k l nodePoolMean
  simp only [card_map,card_smul_finset,hk']
  exact hu

end Window.Pairs
