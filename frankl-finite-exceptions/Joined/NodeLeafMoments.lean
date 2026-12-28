module

public import Joined.NodeLeafTriple

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

def NodeLeafMoments {Ω : Type*} [Fintype Ω] {m N n : ℕ} (mass : Ω → ℝ)
    (σ : Ω → Fin m ↪ Fin n) (τ : Ω → Fin N ↪ Fin n) (F : Finset ℕ → Ω → Row n)
    (V : Finset ℕ) (z : ℕ → ℕ) (K g L U : ℕ) (E : Family n) (H S : ℝ) : Prop :=
  ∀ i ∈ V, ∀ (B : Row m) (C : Row N), B.card = K → C.card+z i = g →
    (∑ x, mass x * trialCutoffAverage B C (-(U:ℤ)) L
      (nodeTrial (σ x) (τ x) (F {i} x) U E) (fun i => (i.natAbs:ℝ)^16)) ≤ H*S^16

open scoped Pointwise in
theorem node_leaf_moments {a b m N n r s : ℕ} (φ : Fin m ↪ Fin n) (ψ : Fin N ↪ Fin n)
    (A M : Row m) (label : Fin s ↪ Fin N) (T : Row N) (ha : Aᶜ.card = a) (hb : (univ.map label)ᶜ.card = b)
    (hM : M ⊆ A) (hT : T ⊆ univ.map label) (w : Fin m → ℝ) (v : Fin N → ℝ)
    (hw : ∀ x, 0 < w x) (hv : ∀ x, 0 < v x)
    (σ : Equiv.Perm (Fin m) → Fin a ↪ Fin n) (τ : Equiv.Perm (Fin N) → Fin b ↪ Fin n)
    (hord : ∀ π ρ, StrictMono (σ π) ∧ StrictMono (τ ρ) ∧
      univ.map (σ π) = (π • Aᶜ).map φ ∧ univ.map (τ ρ) = (ρ • (univ.map label)ᶜ).map ψ)
    (K g L U : ℕ) (hL : L ≤ U) (hk : 8*U ≤ K) (hg : 8*U ≤ g)
    (hK : r*K ≤ a) (hG : 4*(r*g) ≤ 5*b) (hr : 8 ≤ r)
    (Y₁ Y₂ : Finset ℕ) (hd : Disjoint Y₁ Y₂) (ha' : r ≤ 3*Y₁.card) (hb' : r ≤ 3*Y₂.card)
    (hslot : ∀ b : ℕ, r ≤ 3*b → 4*(s/b+1) ≤ g)
    (hp : T = (univ.filter fun j : Fin s => j.val < T.card).map label)
    (X Y S H : ℝ) (hs : 1 ≤ S) (hxy : 0 ≤ X+Y)
    (hx : NodeCyclicTilt r K U M.card w X) (hy : NodeCyclicTilt r g U T.card v Y)
    (hu : X+Y ≤ 1/2) (hcount : ((U:ℝ)+L)*(2*(X+Y)) ≤ 1)
    (V : Finset ℕ) (hV : V ⊆ Y₁ ∨ V ⊆ Y₂) (E : Family n) :
    let Q := nodeRecipients label Y₁ Y₂
    let F (π : Equiv.Perm (Fin m)) := ∏ x ∈ π • M, w x
    let G (ρ : Equiv.Perm (Fin N)) := ∏ y ∈ ρ • T, v y
    let R (U : Finset ℕ) (x : Equiv.Perm (Fin m) × Equiv.Perm (Fin N)) := (x.2 • Q U).map ψ
    let p i := 𝔼 Z ∈ productSlice m N ((K:ℤ)+i).toNat ((g:ℤ)-i).toNat,
      nodeDeviation E i (embedParts φ ψ Z)
    (∑ i ∈ Ioc (-(U:ℤ)) L, p i * nodeStep 16 i) ≤ H*S^16 →
    (∑ i ∈ Ioc (-(U:ℤ)) L, p i * nodeStep 32 i) ≤ H*S^32 →
    NodeLeafMoments (fun x => nodeDesignMass F G x) (fun x => σ x.1) (fun x => τ x.2)
      R V (fun i => (Q {i}).card) K g L U E (2*H+1) S := by
  intro Q F G R p h₁ h₂ i hi B C hB hC
  have hi' : i ∈ Y₁ ∪ Y₂ := mem_union.mpr (hV.imp (fun h => h hi) (fun h => h hi))
  exact node_single_moment φ ψ A M label T ha hb hM hT w v hw hv σ τ hord K g L U hL hk hg
    hK hG hr Y₁ Y₂ hd ha' hb' hslot hp X Y S H hs hxy hx hy hu hcount i hi' E B C hB hC h₁ h₂

end Window.Pairs
