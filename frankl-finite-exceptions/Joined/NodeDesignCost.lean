module

public import Joined.NodeDesignRanks

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

open scoped Pointwise in
theorem node_design_cost {a b m N n : ℕ} (φ : Fin m ↪ Fin n) (ψ : Fin N ↪ Fin n)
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
        ∀ (I : Row n) (c : Fin n → ℝ) (H q J : ℕ) (h₀ δ ε P : ℝ) (B : Family n),
        let p (i : ℤ) := 𝔼 Z ∈ productSlice m N (r*((K:ℤ)+i).toNat) (r*((g:ℤ)-i).toNat),
          nodePoolIndicator I c K g L H q J h₀ δ ε P B r i (embedParts φ ψ Z)
        let u := 𝔼 Z ∈ productSlice m N (r*(K-L)) (r*(g+L)),
          if q ≤ r ∧ (∑ x ∈ embedParts φ ψ Z, c x) < -(r:ℝ)*L/2 then (1:ℝ) else 0
        let cost := ∑ x, nodeDesignMass F G x *
          nodeCost (σ x.1) (τ x.2) I ((x.2 • Q).map ψ) c K g L H q J h₀ δ ε P B r
        ∃ f : ℤ → ℝ,
          cost ≤ 4*H*Real.sqrt u*Real.exp ((X+Y)/2) + ∑ i ∈ Ioc (-(L:ℤ)) L, f i ∧
          ∀ i ∈ Ioc (-(L:ℤ)) L, 0 ≤ p i ∧ p i ≤ 1 ∧
            f i ≤ p i+Real.sqrt (p i)*Real.sqrt (Real.exp (X+Y)-1) ∧
            f i ≤ 2*Real.sqrt (p i)*Real.exp ((X+Y)/2) := by
  intro F G
  obtain ⟨σ,τ,hord,h⟩ := node_design_ranks φ ψ A M D T ha hb hM hT w v hw hv
  refine ⟨σ,τ,hord,?_⟩
  intro Q hQ K g L r j t hk hg hK hG he h₁ h₂ X Y hx hy I c H q J h₀ δ ε P B p u cost
  let h' := h Q hQ K g L r j t hk hg hK hG he h₁ h₂ X Y hx hy
  let V := nodePoolIndicator I c K g L H q J h₀ δ ε P B r
  let f (i : ℤ) := ∑ x, nodeDesignMass F G x *
    nodePoolMean (σ x.1) (τ x.2) ((x.2 • Q).map ψ) K g r i (V i)
  refine ⟨f,?_,?_⟩
  · have hbot := (h' (-(L:ℤ)) (mem_Icc.mpr ⟨le_rfl,by omega⟩)
      (nodeBottomIndicator c q r L) (by intro x;unfold nodeBottomIndicator;split <;> simp)).2.2.2
    have hu : (𝔼 Z ∈ productSlice m N (r*((K:ℤ)+ -(L:ℤ)).toNat) (r*((g:ℤ)- -(L:ℤ)).toNat),
        nodeBottomIndicator c q r L (embedParts φ ψ Z)) = u := by
      rw [show ((K:ℤ)+ -(L:ℤ)).toNat = K-L by omega, show ((g:ℤ)- -(L:ℤ)).toNat = g+L by omega]
      refine expect_congr rfl fun Z _ => ?_
      simp only [nodeBottomIndicator,Nat.cast_ofNat]
      split_ifs <;> rfl
    rw [hu] at hbot
    unfold cost nodeCost
    simp only [mul_add,mul_sum,sum_add_distrib,Nat.cast_ofNat]
    apply add_le_add
    · refine le_trans ?_ ((mul_le_mul_of_nonneg_left hbot (by positivity : 0 ≤ 2*(H:ℝ))).trans_eq
        (by ring))
      rw [mul_sum]
      exact sum_le_sum fun x _ => le_of_eq (by ring)
    · rw [sum_comm]
  · intro i hi
    exact h' i (mem_Icc.mpr ⟨(mem_Ioc.mp hi).1.le,(mem_Ioc.mp hi).2⟩) (V i)
      (by intro x;unfold V nodePoolIndicator;split <;> simp)

end Window.Pairs
