module

public import Joined.NodeUniformCutoff

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_cutoff_moments {m N n : ℕ} (φ : Fin m ↪ Fin n) (ψ : Fin N ↪ Fin n)
    (I : Row n) (hin : univ.map φ ⊆ I) (hout : Disjoint (univ.map ψ) I)
    (c : Fin n → ℝ) (K g L M : ℕ) (h₀ δ ε P : ℝ) (D : Family n)
    (hc : NodeScore I c) (hD : Shifted D) (A : Row m) (B : Row N)
    (ha : A.card = K) (hb : B.card = g) (hk : M ≤ K) (hg : L ≤ g)
    (hK : K+L ≤ m) (hG : g+M ≤ N) :
    let E := modifiedRows I c K h₀ δ ε P D
    let R := trialRead A B true m N
    let p i := 𝔼 Z ∈ productSlice m N ((K:ℤ)+i).toNat ((g:ℤ)-i).toNat,
      nodeDeviation E i (embedParts φ ψ Z)
    ∀ H S : ℝ, (∀ T : (Equiv.Perm (Fin m) × Equiv.Perm (Fin N)) → ℤ,
      (∀ x, T x ∈ Icc (-(M:ℤ)) L ∧ ∀ i ∈ Ioc (-(M:ℤ)) L,
        i ≤ T x ↔ embedParts φ ψ (R x i) ∈ E) →
      (𝔼 x, ((T x).natAbs:ℝ)^16) ≤ H*S^16 ∧ (𝔼 x, ((T x).natAbs:ℝ)^32) ≤ H*S^32) →
      (∑ i ∈ Ioc (-(M:ℤ)) L, p i * nodeStep 16 i) ≤ H*S^16 ∧
      (∑ i ∈ Ioc (-(M:ℤ)) L, p i * nodeStep 32 i) ≤ H*S^32 := by
  intro E R p H S h
  obtain ⟨T,ht,he⟩ := node_uniform_cutoff φ ψ I hin hout c K g L M h₀ δ ε P D hc hD
    A B ha hb hk hg hK hG
  have hu := h T ht
  rw [he 16 (by decide),he 32 (by decide)] at hu
  exact hu

end Window.Pairs
