module

public import Joined.NodeClipCount
public import Joined.NodeDesignMoment
public import Joined.NodePoolRoom

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

open scoped Pointwise in
theorem node_single_moment {a b m N n r s : ℕ} (φ : Fin m ↪ Fin n) (ψ : Fin N ↪ Fin n)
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
    (i : ℕ) (hi : i ∈ Y₁ ∪ Y₂) (E : Family n) (B : Row a) (C : Row b) (hB : B.card = K) :
    let Q := nodeRecipients label Y₁ Y₂ {i}
    C.card+Q.card = g →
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
  intro Q hC
  have hi' : ({i} : Finset ℕ) ⊆ Y₁ ∨ ({i} : Finset ℕ) ⊆ Y₂ := by
    simpa only [singleton_subset_iff, ← mem_union] using hi
  obtain ⟨hq,hq',j,t,hj,ht,h₁,h₂⟩ := node_pool_tilts label Y₁ Y₂ hd (by omega) ha' hb'
    hslot T hT hp w v X Y hx hy {i} hi' 1 (card_singleton _) Nat.one_pos (by omega)
  have ha₀ := (node_pool_room (b:=1) (r:=r) (a:=a) (z:=0) (by omega)
    (by omega) hk hL (by simp)).1
  have hb₀ := node_pool_room (b:=1) (by omega) hG hg hL hq'
  simp only [Nat.one_mul, Nat.cast_one, one_mul] at ha₀ hb₀ h₁ h₂
  exact node_design_moment φ ψ A M (univ.map label) T ha hb hM hT w v hw hv σ τ hord Q hq
    K g L U j t hL (by omega) (by omega) ha₀ hb₀.1 hb₀.2.2.1 hj ht X Y S H hs hxy h₁ h₂
    (node_clip_count U L X Y hxy hu hcount) E B C hB hC

end Window.Pairs
