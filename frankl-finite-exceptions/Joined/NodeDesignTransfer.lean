module

public import Joined.NodeDesignMass
public import Joined.NodeDesignOrders

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

open scoped Pointwise in
theorem node_design_transfer {a b m N n : ℕ} (φ : Fin m ↪ Fin n) (ψ : Fin N ↪ Fin n)
    (A M : Row m) (D T : Row N) (ha : Aᶜ.card = a) (hb : Dᶜ.card = b)
    (hM : M ⊆ A) (hT : T ⊆ D) (w : Fin m → ℝ) (v : Fin N → ℝ)
    (hw : ∀ x, 0 < w x) (hv : ∀ x, 0 < v x) :
    let F (π : Equiv.Perm (Fin m)) := ∏ x ∈ π • M, w x
    let G (ρ : Equiv.Perm (Fin N)) := ∏ y ∈ ρ • T, v y
    ∃ (σ : Equiv.Perm (Fin m) → Fin a ↪ Fin n) (τ : Equiv.Perm (Fin N) → Fin b ↪ Fin n),
      (∀ π ρ, StrictMono (σ π) ∧ StrictMono (τ ρ) ∧
        univ.map (σ π) = (π • Aᶜ).map φ ∧ univ.map (τ ρ) = (ρ • Dᶜ).map ψ ∧
        ∀ Q ⊆ D, Disjoint (univ.map (τ ρ)) ((ρ • Q).map ψ)) ∧
      ∀ (Q : Row N), Q ⊆ D → ∀ (k l j i : ℕ), k ≤ a → l ≤ b →
        T.card = j+i → (T ∩ Q).card = i → ∀ (X Y : ℝ),
        NodeTiltBound k M.card 0 w X → NodeTiltBound (l+Q.card) j i v Y →
        ∀ f : Row n → ℝ, (∀ x, f x = 0 ∨ f x = 1) →
        let p := 𝔼 Z ∈ productSlice m N k (l+Q.card), f (embedParts φ ψ Z)
        let z := ∑ x, nodeDesignMass F G x *
          (𝔼 U ∈ slice a k, 𝔼 V ∈ slice b l,
            f (embedParts (σ x.1) (τ x.2) (U,V) ∪ (x.2 • Q).map ψ))
        0 ≤ p ∧ p ≤ 1 ∧ z ≤ p+Real.sqrt p*Real.sqrt (Real.exp (X+Y)-1) ∧
          z ≤ 2*Real.sqrt p*Real.exp ((X+Y)/2) := by
  intro F G
  obtain ⟨σ,τ,h⟩ := node_design_orders φ ψ A D ha hb
  refine ⟨σ,τ,fun π ρ => ?_,?_⟩
  · obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := h π ρ
    exact ⟨h₁,h₂,h₃,h₄,fun Q hQ => (h₅ Q hQ).1⟩
  intro Q hQ k l j i hk hl h₁ h₂ X Y hx hy f hf p z
  obtain ⟨B,hB⟩ := powersetCard_nonempty.mpr (show k ≤ Aᶜ.card by omega)
  obtain ⟨C,hC⟩ := powersetCard_nonempty.mpr (show l ≤ Dᶜ.card by omega)
  have hp : 0 ≤ p := expect_nonneg fun Z _ => by rcases hf (embedParts φ ψ Z) with h|h <;> rw [h] <;> norm_num
  have hp' : p ≤ 1 := by
    unfold p
    rw [expect_eq_sum_div_card]
    by_cases hz : (productSlice m N k (l+Q.card)).card = 0
    · simp [hz]
    rw [div_le_one (by positivity)]
    exact (sum_le_sum fun Z _ => (show f (embedParts φ ψ Z) ≤ 1 by
      rcases hf (embedParts φ ψ Z) with h|h <;> rw [h] <;> norm_num)).trans_eq (by simp)
  have g := node_free_tilt (i := 0) (j := M.card) A M ∅ B D T Q C hM (empty_subset _) hB
    hT hQ hC rfl (by simp) h₁ h₂ w v X Y (by simpa using hx) hy
    (fun Z => f (embedParts φ ψ Z)) (fun Z => hf _) p (by simpa [p])
  obtain ⟨_,_,he⟩ := node_design_mass F G (fun _ => prod_pos fun _ _ => hw _)
    (fun _ => prod_pos fun _ _ => hv _)
  have heq : z = (𝔼 π, 𝔼 ρ, F π*G ρ*
      (𝔼 U ∈ (π • Aᶜ).powersetCard k, 𝔼 V ∈ (ρ • Dᶜ).powersetCard l,
        f (embedParts φ ψ (U,V∪ρ • Q)))) / ((𝔼 π, F π)*(𝔼 ρ, G ρ)) := by
    unfold z
    rw [he]
    congr 1
    refine expect_congr rfl fun π _ => expect_congr rfl fun ρ _ => ?_
    rw [((h π ρ).2.2.2.2 Q hQ).2 k l f]
  rw [heq]
  simp only [smul_finset_empty,union_empty] at g
  exact ⟨hp,hp',g.1,g.2 hp'⟩

end Window.Pairs
