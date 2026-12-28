module

public import Joined.Tree.ActualDesignatedSlotLaw

@[expose] public section

open Finset Window LastTools
open scoped BigOperators Pointwise

namespace WindowTree

attribute [local instance] Classical.propDecidable

set_option maxHeartbeats 850000 in
/-- At zero rejection density the actual designated node has zero
failure, also under positive non-uniform weights. -/
theorem actual_designated_failure_zero (J q : ℕ) (hJ : 8 ≤ J) (hq : 1000*J < q) :
    ∃ k₀ : ℕ, ∀ {m N n : ℕ} (A M : Row m) (B T R : Row N) (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n)
      (hd : Disjoint (univ.map σ) (univ.map τ)) (hσ : StrictMono σ) (hτ : StrictMono τ)
      (E : CompletedOrderData (m-A.card) (N-B.card) n) (hshift : Shifted E.family)
      (hEJ : E.J = J) (hEq : E.q = q) (b : ℕ) (hb : q ≤ b)
      (hKL : E.L ≤ E.K) (hk : k₀ ≤ E.K-E.L) (hl : k₀ ≤ E.g+E.L)
      (hkm : (E.K-E.L)+(E.K-E.L) ≤ m) (hlN : (E.g+E.L)+(E.g+E.L) ≤ N)
      (hM : M ⊆ A) (hT : T ⊆ B) (hR : R ⊆ B)
      (hRsize : R.card ≤ b*E.g) (hI : b*(E.K-E.L) ≤ m-A.card)
      (hO : b*(E.g+E.L)-R.card ≤ N-B.card)
      (w : Fin m → ℝ) (u : Fin N → ℝ) (hw : ∀ x, 0 < w x) (hu : ∀ x, 0 < u x)
      (X Y : ℝ)
      (hX : let Q (S : Row m) := Real.exp (logCellLikelihood univ w M.card 0 S)
        (𝔼 S ∈ slice m (b*(E.K-E.L)), (Q S/smean univ (b*(E.K-E.L)) Q-1)^2) ≤ Real.exp X-1)
      (hY : let i := (T∩R).card
        let Q (S : Row N) := Real.exp (logCellLikelihood univ u (T.card-i) i S)
        (𝔼 S ∈ slice N (b*(E.g+E.L)), (Q S/smean univ (b*(E.g+E.L)) Q-1)^2) ≤ Real.exp Y-1),
      let δ := density (productSlice m N (E.K-E.L) (E.g+E.L))
        (· ∉ acceptedProductSlice σ τ E.family (E.K-E.L) (E.g+E.L))
      δ = 0 →
      let W (π : Equiv.Perm (Fin m)) := ∏ x ∈ π • M,w x
      let Z (ρ : Equiv.Perm (Fin N)) := ∏ x ∈ ρ • T,u x
      (𝔼 π : Equiv.Perm (Fin m), 𝔼 ρ : Equiv.Perm (Fin N),
        W π*Z ρ*designatedFailure
          (E.withOrders (realizedFreeEmbedding A π σ) (realizedFreeEmbedding B ρ τ))
          ((ρ • R).map τ) b)/((𝔼 π, W π)*(𝔼 ρ, Z ρ)) ≤ 0 := by
  obtain ⟨C,c,κ,δ₀,k₀,hC,hc,hκ,hδ₀,hpool⟩ := marked_completed_pool_failure J q hJ hq
  refine ⟨k₀,?_⟩
  intro m N n A M B T R σ τ hd hσ hτ E hshift hEJ hEq b hb hKL hk hl hkm hlN hM hT hR
    hRsize hI hO w u hw hu X Y hX hY δ hδ W Z
  obtain ⟨P,Q,hP,hQ,hMP,hTQ,he⟩ := actual_designated_branch_node_law
    A M B T R σ τ hd E b hM hT hR hKL hRsize hI hO w u
  dsimp only at he
  rw [he]
  let i := (T∩R).card
  have hMi : M ∈ slice m (M.card+0) := mem_powersetCard.mpr ⟨subset_univ _,by simp⟩
  have hTi : T ∈ slice N (T.card-i+i) := mem_powersetCard.mpr
    ⟨subset_univ _,(Nat.sub_add_cancel (card_le_card inter_subset_left)).symm⟩
  have hi : b*(E.K-E.L) ≤ m := by simpa only [(mem_powersetCard.mp hP).2,Fintype.card_fin] using card_le_univ P
  have ho : b*(E.g+E.L) ≤ N := by simpa only [(mem_powersetCard.mp hQ).2,Fintype.card_fin] using card_le_univ Q
  have hh := hpool (k := E.K-E.L) (l := E.g+E.L) (b := b) (upper := E.K+E.L)
    hk hl hkm hlN hb hi ho (by omega) σ τ E.family hshift hd hσ hτ M P T Q hMi hP
    (by rw [hMP,card_empty]) hTi hQ (by rw [hTQ]) w u hw hu X Y hX hY
  dsimp only at hh
  let bad (S : RowPair m N) := ¬upperRankRepair E.family (univ.map σ) b
    (E.K-E.L+(E.g+E.L)) (E.K+E.L) (J*b/q) (embedParts σ τ S)
  let p := 𝔼 S ∈ productSlice m N (b*(E.K-E.L)) (b*(E.g+E.L)), if bad S then (1 : ℝ) else 0
  have hp : 0 ≤ p := expect_nonneg fun _ _ => by split <;> norm_num
  have h₀ : p = 0 := by
    apply le_antisymm _ hp
    have h := hh.1
    change p ≤ 16*(δ/(b : ℝ)^(J-1))+C*b*δ^(1+c)+18*(b : ℝ)^2*δ^2 at h
    simpa only [hδ,zero_div,mul_zero,Real.zero_rpow (by linarith only [hc] : 1+c ≠ 0),zero_pow (by decide : (2 : ℕ) ≠ 0),add_zero] using h
  have htilt := hh.2.2
  change _ ≤ p+Real.sqrt p*Real.sqrt (Real.exp (X+Y)-1) at htilt
  rw [h₀,Real.sqrt_zero,zero_mul,add_zero] at htilt
  simpa only [show E.K-E.L+(E.g+E.L) = E.K+E.g by omega,← hEJ,← hEq] using htilt

end WindowTree
