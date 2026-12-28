module

public import Joined.NodeDesignBias
public import Joined.NodeEndpointBias
public import Joined.NodePriceVariance

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 3500000

open scoped Pointwise in
theorem node_leaf_bias {a b m N n r s : ℕ} (φ : Fin m ↪ Fin n) (ψ : Fin N ↪ Fin n)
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
    (X Y : ℝ)
    (hx : NodeCyclicTilt r K U M.card w X) (hy : NodeCyclicTilt r g U T.card v Y)
    (hu : X+Y ≤ 1) (hpos : 0 < U) (V : Finset ℕ) (hV : V ⊆ Y₁ ∨ V ⊆ Y₂)
    (I : Row n) (hφ : univ.map φ = I) (hψ : univ.map ψ = Iᶜ)
    (c : Fin n → ℝ) (P h₀ ε C : ℝ) (hP : 1 ≤ P) (hh : h₀+ε*P ≤ P) (hC : 0 ≤ C)
    (hc : ∀ x, |c x| ≤ C) (hs : ∑ x, c x^2 ≤ r*P^2)
    (hc₁ : ∑ x, c (φ x) = 0) (hc₂ : ∑ x, c (ψ x) = 0) :
    let F (π : Equiv.Perm (Fin m)) := ∏ x ∈ π • M, w x
    let G (ρ : Equiv.Perm (Fin N)) := ∏ y ∈ ρ • T, v y
    let Q := nodeRecipients label Y₁ Y₂
    let Ω := Equiv.Perm (Fin m) × Equiv.Perm (Fin N)
    let R (u : Finset ℕ) (x : Ω) := (x.2 • Q u).map ψ
    NodeLeafBias (nodeDesignMass F G) (fun x => σ x.1) (fun x => τ x.2) R V c K g L U h₀ ε P
      (2*Real.exp 6*(Real.exp 1+Real.exp (576*Real.exp (12*C)))) := by
  intro F G Q Ω R i hi
  have hi' : i ∈ Y₁ ∪ Y₂ := mem_union.mpr (hV.imp (fun h => h hi) (fun h => h hi))
  have hi'' : ({i} : Finset ℕ) ⊆ Y₁ ∨ ({i} : Finset ℕ) ⊆ Y₂ := by
    simpa only [singleton_subset_iff, ← mem_union] using hi'
  obtain ⟨hq,hq',j,t,hj,ht,h₁,h₂⟩ := node_pool_tilts label Y₁ Y₂ hd (by omega) ha' hb'
    hslot T hT hp w v X Y hx hy {i} hi'' 1 (card_singleton _) Nat.one_pos (by omega)
  have ha₀ := (node_pool_room (b:=1) (r:=r) (a:=a) (z:=0) (by omega)
    (by omega) hk hL (by simp)).1
  have hb₀ := node_pool_room (b:=1) (by omega) hG hg hL hq'
  simp only [Nat.cast_one,one_mul] at ha₀ hb₀ h₁ h₂
  have ham : a ≤ m := by rw [← ha]; simpa using card_le_univ Aᶜ
  have hbn : b ≤ N := by rw [← hb]; simpa using card_le_univ (univ.map label)ᶜ
  have hR := node_price_variance φ ψ I hφ hψ (by omega) (by omega : U < K)
    (by omega : U < g) (by omega) (by omega) c P hs
  have hout : Disjoint (univ.map ψ) I := by rw [hψ];exact disjoint_compl_left
  have hP' : 0 < P := by linarith
  have hbound (z : ℤ) (hz : -(U:ℤ) ≤ z) (hz' : z ≤ U) :
      (∑ x : Ω, nodeDesignMass F G x * Real.exp (6/P*nodeBias (σ x.1) (τ x.2)
        (R {i} x) c K g z)) ≤ Real.exp 1+Real.exp (576*Real.exp (12*C)) := by
    let k := ((K:ℤ)+z).toNat
    let l := ((↑(g-(Q {i}).card:ℕ):ℤ)-z).toNat
    have hz₀ : (Q {i}).card ≤ g-U := hb₀.2.2.1
    have hk' : K-U ≤ k ∧ k ≤ K+U := by unfold k;omega
    have hl' : g-U ≤ l+(Q {i}).card ∧ l+(Q {i}).card ≤ g+U := by unfold l;omega
    have hv' := node_design_bias φ ψ A M label T ha hb hM hT w v hw hv σ τ hord I hφ.le hout
      (Q {i}) hq K g k l j t z (by omega) (by omega) (by unfold k;omega) (by unfold l;omega)
      hj ht X Y (h₁ _ hk'.1 hk'.2) (h₂ _ hl'.1 hl'.2) c (6/P) C (4*P^2)
      (by omega) (by omega) hc₁ hc₂ hc (by
        refine le_trans ?_ hR
        exact add_le_add (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (Nat.cast_le.mpr hk'.2) (by positivity)) (by positivity))
          (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (Nat.cast_le.mpr hl'.2) (by positivity)) (by positivity)))
    refine hv'.trans (add_le_add (Real.exp_le_exp.mpr hu) (Real.exp_le_exp.mpr ?_))
    rw [show (2*(6/P))^2*(4*P^2) = 576 by field_simp;ring,abs_of_pos (by positivity)]
    gcongr
    rw [← mul_div_assoc,div_le_iff₀ hP']; linarith
  simp only [Nat.cast_ofNat]
  have hm := (node_design_mass F G (fun _ => prod_pos fun _ _ => hw _)
    (fun _ => prod_pos fun _ _ => hv _)).1
  exact node_endpoint_bias _ hm _ _ _ P h₀ ε hP' hh (hbound _ le_rfl (by omega))
    (hbound L (by omega) (by omega))

end Window.Pairs
