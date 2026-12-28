module

public import Joined.Tree.DesignatedBranchTiltedLaw

@[expose] public section

open Finset Window LastTools
open scoped BigOperators Pointwise

namespace WindowTree

attribute [local instance] Classical.propDecidable

set_option maxHeartbeats 950000 in
/-- The marked repair estimate bounds the sum of the actual
weighted designated failure probabilities along one recipient
path. The two likelihood inputs read the exact occupied cells. -/
theorem actual_designated_branch_failure_bound (J q : ℕ) (hJ : 8 ≤ J) (hq : 1000*J < q) :
    ∃ (C c κ δ₀ : ℝ) (k₀ : ℕ), 0 < C ∧ 0 < c ∧ 0 < κ ∧ 0 < δ₀ ∧
    ∀ {m N n d B₀ : ℕ} (A M : Row m) (B T : Row N) (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n)
      (hd : Disjoint (univ.map σ) (univ.map τ)) (hσ : StrictMono σ) (hτ : StrictMono τ)
      (E : CompletedOrderData (m-A.card) (N-B.card) n) (hshift : Shifted E.family)
      (hEJ : E.J = J) (hEq : E.q = q)
      (hKL : E.L ≤ E.K) (hk : k₀ ≤ E.K-E.L) (hl : k₀ ≤ E.g+E.L)
      (hkm : (E.K-E.L)+(E.K-E.L) ≤ m) (hlN : (E.g+E.L)+(E.g+E.L) ≤ N)
      (hM : M ⊆ A) (hT : T ⊆ B) (b : ℕ → ℕ) (R : ℕ → Row N)
      (hsize : ∀ t ∈ range d, (q : ℝ)*(5/4)^t ≤ b t)
      (hidx : ∀ t ∈ range d, t ≤ b t)
      (hroom : ∀ t ∈ range d, R t ⊆ B ∧ (R t).card ≤ b t*E.g ∧
        b t*(E.K-E.L) ≤ m-A.card ∧ b t*(E.g+E.L)-(R t).card ≤ N-B.card)
      (w : Fin m → ℝ) (u : Fin N → ℝ) (hw : ∀ x, 0 < w x) (hu : ∀ x, 0 < u x),
      let δ := density (productSlice m N (E.K-E.L) (E.g+E.L))
        (· ∉ acceptedProductSlice σ τ E.family (E.K-E.L) (E.g+E.L))
      0 < δ → δ ≤ 1 → δ ≤ δ₀ → δ^(κ/2) ≤ 1/2 → 2 ≤ (κ/2)*B₀ →
      ∀ (V τ₀ T₀ : ℝ), 0 ≤ V → 0 ≤ τ₀ → τ₀ ≤ T₀ →
      Real.exp (V*T₀^2/2)*δ^(κ/4) ≤ 1/4 →
      ∀ X Y : ℕ → ℝ,
      (∀ t ∈ range d, X t+Y t ≤ V*b t*τ₀^2) →
      (∀ t ∈ range d,
        let Q (S : Row m) := Real.exp (logCellLikelihood univ w M.card 0 S)
        (𝔼 S ∈ slice m (b t*(E.K-E.L)), (Q S/smean univ (b t*(E.K-E.L)) Q-1)^2) ≤ Real.exp (X t)-1) →
      (∀ t ∈ range d,
        let i := (T∩R t).card
        let Q (S : Row N) := Real.exp (logCellLikelihood univ u (T.card-i) i S)
        (𝔼 S ∈ slice N (b t*(E.g+E.L)), (Q S/smean univ (b t*(E.g+E.L)) Q-1)^2) ≤ Real.exp (Y t)-1) →
      let W (π : Equiv.Perm (Fin m)) := ∏ x ∈ π • M,w x
      let Z (ρ : Equiv.Perm (Fin N)) := ∏ x ∈ ρ • T,u x
      let p (t : ℕ) := (𝔼 π : Equiv.Perm (Fin m), 𝔼 ρ : Equiv.Perm (Fin N),
        W π*Z ρ*designatedFailure
          (E.withOrders (realizedFreeEmbedding A π σ) (realizedFreeEmbedding B ρ τ))
          ((ρ • R t).map τ) (b t))/((𝔼 π, W π)*(𝔼 ρ, Z ρ))
      (∑ t ∈ range d, p t) ≤
        80*(δ/(q : ℝ)^(J-1))+((C*B₀+18*(B₀ : ℝ)^2)*B₀+2)*δ^(1+min c 1)+
        (τ₀*Real.sqrt (V*δ))*
          (B₀*(Real.sqrt ((B₀ : ℝ)*(16+C*B₀+18*(B₀ : ℝ)^2))*Real.exp (V*B₀*T₀^2/2))+2) := by
  obtain ⟨C,c,κ,δ₀,k₀,hC,hc,hκ,hδ₀,hbranch⟩ := marked_repair_branch_failure_sum J q hJ hq
  refine ⟨C,c,κ,δ₀,k₀,hC,hc,hκ,hδ₀,?_⟩
  intro m N n d B₀ A M B T σ τ hd hσ hτ E hshift hEJ hEq hKL hk hl hkm hlN hM hT
    b R hsize hidx hroom w u hw hu δ hδ hδ₁ hδsmall hδpow hB V τ₀ T₀ hV hτ₀ hτT hsm X Y hXY hX hY W Z p
  let bad (t : ℕ) (S : RowPair m N) := ¬upperRankRepair E.family (univ.map σ) (b t)
    (E.K+E.g) (E.K+E.L) (E.J*b t/E.q) (embedParts σ τ S)
  have hnode (t : ℕ) (ht : t ∈ range d) : ∃ P : Row m, ∃ Q : Row N,
      P ∈ slice m (b t*(E.K-E.L)) ∧ Q ∈ slice N (b t*(E.g+E.L)) ∧
      M∩P = ∅ ∧ T∩Q = T∩R t ∧
      p t = (𝔼 π : Equiv.Perm (Fin m), 𝔼 ρ : Equiv.Perm (Fin N),
        W π*Z ρ*(if bad t (π • P,ρ • Q) then (1 : ℝ) else 0))/((𝔼 π, W π)*(𝔼 ρ, Z ρ)) := by
    obtain ⟨hr,hr',hi,ho⟩ := hroom t ht
    exact actual_designated_branch_node_law A M B T (R t) σ τ hd E (b t) hM hT hr hKL hr' hi ho w u
  choose P Q hh using hnode
  let P₀ (t : ℕ) := if ht : t ∈ range d then P t ht else ∅
  let Q₀ (t : ℕ) := if ht : t ∈ range d then Q t ht else ∅
  have hparts (t : ℕ) (ht : t ∈ range d) :
      P₀ t ∈ slice m (b t*(E.K-E.L)) ∧ Q₀ t ∈ slice N (b t*(E.g+E.L)) ∧
      M∩P₀ t = ∅ ∧ T∩Q₀ t = T∩R t ∧
      p t = (𝔼 π : Equiv.Perm (Fin m), 𝔼 ρ : Equiv.Perm (Fin N),
        W π*Z ρ*(if bad t (π • P₀ t,ρ • Q₀ t) then (1 : ℝ) else 0))/((𝔼 π, W π)*(𝔼 ρ, Z ρ)) := by
    simpa only [P₀,Q₀,dif_pos ht] using hh t ht
  have hcap (t : ℕ) (ht : t ∈ range d) : b t*(E.K-E.L) ≤ m ∧ b t*(E.g+E.L) ≤ N := by
    obtain ⟨hp,hq,_,_,_⟩ := hparts t ht
    exact ⟨(mem_powersetCard.mp hp).2.symm.le.trans (by simpa only [Fintype.card_fin] using card_le_univ (P₀ t)),
      (mem_powersetCard.mp hq).2.symm.le.trans (by simpa only [Fintype.card_fin] using card_le_univ (Q₀ t))⟩
  have hbound := hbranch (m := m) (N := N) (n := n) (k := E.K-E.L) (l := E.g+E.L)
    (upper := E.K+E.L) (d := d) (B := B₀)
    hk hl hkm hlN (by omega) σ τ E.family hshift hd hσ hτ b hsize hidx hcap M T P₀ Q₀
    (fun t ht => ⟨(hparts t ht).1,(hparts t ht).2.1⟩) w u hw hu hδ hδ₁ hδsmall hδpow hB
    V τ₀ T₀ hV hτ₀ hτT hsm X Y hXY
    (fun t ht => by
      dsimp only
      rw [(hparts t ht).2.2.1,card_empty,Nat.sub_zero]
      exact hX t ht)
    (fun t ht => by
      dsimp only
      rw [(hparts t ht).2.2.2.1]
      exact hY t ht)
  have he : E.K-E.L+(E.g+E.L) = E.K+E.g := by omega
  refine le_trans (le_of_eq (sum_congr rfl fun t ht => (hparts t ht).2.2.2.2)) ?_
  simpa only [bad,he,hEJ,hEq] using hbound

end WindowTree
