module

public import Joined.NodeMomentTransfer
public import Joined.NodeOrderUnique
public import Joined.NodeTrialMoment

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

open scoped Pointwise in
theorem node_design_moment {a b m N n : ℕ} (φ : Fin m ↪ Fin n) (ψ : Fin N ↪ Fin n)
    (A M : Row m) (D T : Row N) (ha : Aᶜ.card = a) (hb : Dᶜ.card = b)
    (hM : M ⊆ A) (hT : T ⊆ D) (w : Fin m → ℝ) (v : Fin N → ℝ)
    (hw : ∀ x, 0 < w x) (hv : ∀ x, 0 < v x)
    (σ : Equiv.Perm (Fin m) → Fin a ↪ Fin n) (τ : Equiv.Perm (Fin N) → Fin b ↪ Fin n)
    (hord : ∀ π ρ, StrictMono (σ π) ∧ StrictMono (τ ρ) ∧
      univ.map (σ π) = (π • Aᶜ).map φ ∧ univ.map (τ ρ) = (ρ • Dᶜ).map ψ)
    (Q : Row N) (hq : Q ⊆ D) (K g L U j t : ℕ) (hL : L ≤ U) (hk : U ≤ K) (hg : U ≤ g)
    (hK : K+U ≤ a) (hG : g+U ≤ b) (he : Q.card ≤ g-U)
    (hj : T.card = j+t) (ht : (T ∩ Q).card = t) (X Y S H : ℝ) (hs : 1 ≤ S) (hxy : 0 ≤ X+Y)
    (hx : ∀ k, K-U ≤ k → k ≤ K+U → NodeTiltBound k M.card 0 w X)
    (hy : ∀ l, g-U ≤ l → l ≤ g+U → NodeTiltBound l j t v Y)
    (hcount : ((Ioc (-(U:ℤ)) L).card:ℝ)*(Real.exp (X+Y)-1) ≤ 1)
    (E : Family n) (B : Row a) (C : Row b) (hB : B.card = K) (hC : C.card+Q.card = g) :
    let F (π : Equiv.Perm (Fin m)) := ∏ x ∈ π • M, w x
    let G (ρ : Equiv.Perm (Fin N)) := ∏ y ∈ ρ • T, v y
    let R (ρ : Equiv.Perm (Fin N)) := (ρ • Q).map ψ
    let p i := 𝔼 Z ∈ productSlice m N ((K:ℤ)+i).toNat ((g:ℤ)-i).toNat,
      nodeDeviation E i (embedParts φ ψ Z)
    (∑ i ∈ Ioc (-(U:ℤ)) L, p i * nodeStep 16 i) ≤ H*S^16 →
    (∑ i ∈ Ioc (-(U:ℤ)) L, p i * nodeStep 32 i) ≤ H*S^32 →
    (∑ x, nodeDesignMass F G x * trialCutoffAverage B C (-(U:ℤ)) L
      (nodeTrial (σ x.1) (τ x.2) (R x.2) U E) (fun i => (i.natAbs:ℝ)^16)) ≤
        (2*H+1)*S^16 := by
  intro F G R p h₁ h₂
  obtain ⟨σ',τ',h',hr⟩ := node_design_ranks φ ψ A M D T ha hb hM hT w v hw hv
  have eσ : σ' = σ := by
    funext π
    exact node_order_unique _ _ (h' π 1).1 (hord π 1).1
      ((h' π 1).2.2.1.trans (hord π 1).2.2.1.symm)
  have eτ : τ' = τ := by
    funext ρ
    exact node_order_unique _ _ (h' 1 ρ).2.1 (hord 1 ρ).2.1
      ((h' 1 ρ).2.2.2.1.trans (hord 1 ρ).2.2.2.symm)
  subst σ' τ'
  let z i := ∑ x, nodeDesignMass F G x *
    nodePoolMean (σ x.1) (τ x.2) (R x.2) K g 1 i (nodeDeviation E i)
  have hm (π ρ) := node_trial_moment (σ π) (τ ρ) (R ρ) K g L U E B C hB
    (by simpa only [R,card_map,card_smul_finset] using hC)
  simp_rw [hm,mul_sum,← mul_assoc]
  rw [sum_comm]
  simp_rw [← sum_mul]
  apply node_moment_transfer _ _ p z S H (Real.exp (X+Y)-1) hs
    (sub_nonneg.mpr (Real.one_le_exp_iff.mpr hxy)) hcount h₁ h₂
  intro i hi
  rw [mem_Ioc] at hi
  have hu := hr Q hq K g U 1 j t hk hg (by simpa) (by simpa) (by simpa) hj ht X Y
    (by simpa using hx) (by simpa using hy) i (mem_Icc.mpr (by omega))
    (nodeDeviation E i) (by intro x;unfold nodeDeviation baseline;split_ifs <;> norm_num)
  simp only [one_mul] at hu
  exact ⟨hu.1,hu.2.2.1⟩

end Window.Pairs
