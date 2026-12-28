module

public import Joined.NodeDesignMap

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

open scoped Pointwise in
theorem node_design_orders {a b m N n : ℕ} (φ : Fin m ↪ Fin n) (ψ : Fin N ↪ Fin n)
    (A : Row m) (D : Row N) (ha : Aᶜ.card = a) (hb : Dᶜ.card = b) :
    ∃ (σ : Equiv.Perm (Fin m) → Fin a ↪ Fin n) (τ : Equiv.Perm (Fin N) → Fin b ↪ Fin n),
      ∀ π ρ, StrictMono (σ π) ∧ StrictMono (τ ρ) ∧
      univ.map (σ π) = (π • Aᶜ).map φ ∧ univ.map (τ ρ) = (ρ • Dᶜ).map ψ ∧
      ∀ Q ⊆ D, Disjoint (univ.map (τ ρ)) ((ρ • Q).map ψ) ∧
      ∀ (k l : ℕ) (f : Row n → ℝ),
        (𝔼 X ∈ slice a k, 𝔼 Y ∈ slice b l,
          f (embedParts (σ π) (τ ρ) (X,Y) ∪ (ρ • Q).map ψ)) =
        𝔼 U ∈ (π • Aᶜ).powersetCard k, 𝔼 V ∈ (ρ • Dᶜ).powersetCard l,
          f (embedParts φ ψ (U,V∪ρ • Q)) := by
  obtain ⟨σ,hσ⟩ := node_design_map φ A ha
  obtain ⟨τ,hτ⟩ := node_design_map ψ D hb
  refine ⟨σ,τ,?_⟩
  intro π ρ
  obtain ⟨h₁,h₂,_,h₃⟩ := hσ π
  obtain ⟨h₄,h₅,h₆,h₇⟩ := hτ ρ
  refine ⟨h₁,h₄,h₂,h₅,?_⟩
  intro Q hQ
  refine ⟨h₆ Q hQ,?_⟩
  intro k l f
  simp only [embedParts,map_union,union_assoc]
  rw [h₃ k (fun X => 𝔼 Y ∈ slice b l, f (X ∪ (Y.map (τ ρ) ∪ (ρ • Q).map ψ)))]
  exact expect_congr rfl fun U _ => h₇ l (fun Y => f (U.map φ ∪ (Y ∪ (ρ • Q).map ψ)))

end Window.Pairs
