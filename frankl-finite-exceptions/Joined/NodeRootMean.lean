module

public import Joined.NodeDesignCover
public import Joined.NodeDesignMarginals
public import Joined.NodeRootCertificate
public import Joined.NodeRootWitness

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

open scoped Pointwise in
theorem node_root_mean {m N n a b t z k l : ℕ} (φ : Fin m ↪ Fin n) (ψ : Fin N ↪ Fin n)
    (I : Row n) (hφ : univ.map φ = I) (hψ : univ.map ψ = Iᶜ)
    (A M : Row m) (D T : Row N) (hM : M ⊆ A) (hT : T ⊆ D)
    (w : Fin m → ℝ) (v : Fin N → ℝ) (hw : ∀ x, 0 < w x) (hv : ∀ x, 0 < v x)
    (σ : Equiv.Perm (Fin m) → Fin k ↪ Fin n) (τ : Equiv.Perm (Fin N) → Fin l ↪ Fin n)
    (hσ : ∀ π, univ.map (σ π) = (π • Aᶜ).map φ)
    (hτ : ∀ ρ, univ.map (τ ρ) = (ρ • Dᶜ).map ψ)
    (c : Fin n → ℝ) (K g L H q J : ℕ) (h₀ δ ε P : ℝ) (B : Family n)
    (hc : NodeScore I c) (hB : Shifted B)
    (hadm : ∀ U : Fin (a+b) → Row n, (∀ i, U i ∈ B) →
      t ≤ (univ.filter fun x => ∀ i, x ∉ U i).card)
    (hzero : ∑ i, c i = 0) (ht : A.card+z = t) (hz : J*(a+b)/q < z)
    (ha : q ≤ a) (hb : q ≤ b) (hra : 5*a ≤ 3*(a+b)) (hrb : 5*b ≤ 3*(a+b))
    (hP : 1 ≤ P) (he : 0 ≤ ε) (hδ : 0 < δ) (hs : ε*P+h₀ ≤ δ*P/10)
    (hLM : 4*L ≤ H) (hMK : 8*H ≤ K) (hMg : 8*H ≤ g)
    (hm : k = (a+b)*K+z) (hn : l+z = (a*g-D.card)+(b*g-D.card))
    (hO : 4*((a+b)*g) ≤ 5*l) (hf : 4*D.card ≤ a*g) (hf' : 4*D.card ≤ b*g)
    (hzL : z ≤ (a+b)*L) (hL : (L:ℝ) ≤ P^2)
    (β C d S α : ℝ) (hβ : 0 < β) (hC : 0 ≤ C) (hd : 0 ≤ d) (hS : 0 < S) (hα : 0 ≤ α)
    (hx : DesignationData univ M.card (A.card-M.card) w (fun x => c (φ x)) β C d (a+b:ℕ) S α)
    (hy : DesignationData univ T.card (D.card-T.card) v (fun y => c (ψ y)) β C d (a+b:ℕ) S α)
    (hδP : 40 ≤ δ*P) (hlarge : 12 ≤ (δ/40)^3*P)
    (p u : Equiv.Perm (Fin m) × Equiv.Perm (Fin N) → AdjacentRankCap) :
    let E := Real.exp (2*C)
    let W := 8*E^2/β*(1+2)*2 + 2*(2:ℝ)^2*E^2
    let F (π : Equiv.Perm (Fin m)) := ∏ x ∈ π • M, w x
    let G (ρ : Equiv.Perm (Fin N)) := ∏ y ∈ ρ • T, v y
    W*d*(1+α*S^2) ≤ δ*P/20 →
    (∑ x, nodeDesignMass F G x *
      (let O := nodeOrder (σ x.1) (τ x.2) I c K g L H q J h₀ δ ε P B
       let R := (x.2 • D).map ψ
       nodeEval O R a (p x) (fun i => (i:ℝ)) + nodeEval O R b (u x) (fun i => (i:ℝ)))) ≤ z := by
  intro E W F G hcost
  let Ω := Equiv.Perm (Fin m) × Equiv.Perm (Fin N)
  let O (x : Ω) := nodeOrder (σ x.1) (τ x.2) I c K g L H q J h₀ δ ε P B
  let R (x : Ω) := (x.2 • D).map ψ
  let V (x : Ω) := (x.1 • A).map φ
  choose π hπ using fun x : Ω => node_root_witness (O x) (R x) a b (p x) (u x)
  let Q (x : Ω) := artificialCappedBlock (O x) (R x) a (p x) true (π x) 0 0 +
    artificialCappedBlock (O x) (R x) b (u x) true (nodeReverse (π x)) 0 0
  obtain ⟨hp,hu,_⟩ := node_design_mass F G (fun _ => prod_pos fun _ _ => hw _)
    (fun _ => prod_pos fun _ _ => hv _)
  obtain ⟨hX,hY⟩ := node_design_marginals A M D T hM hT w v hw hv
  have hz' : 0 < z := lt_of_le_of_lt (Nat.zero_le _) hz
  have hr : 1 ≤ a+b := by
    by_contra! h
    have hzab : a+b = 0 := by omega
    rw [hzab,zero_mul] at hzL
    omega
  have hcert (x : Ω) (_ : x ∈ univ) (h : (z:ℤ) ≤ Q x) :
      ((a+b:ℕ):ℝ)*δ*P/10 ≤ (∑ i ∈ x.2 • D, c (ψ i)) - ∑ i ∈ x.1 • A, c (φ i) := by
    obtain ⟨hin,hout,hfree,hmiss⟩ := node_design_cover φ ψ I hφ hψ A D x.1 x.2 _ _ (hσ _) (hτ _)
    have hr' : (R x).card = D.card := by unfold R;rw [card_map,card_smul_finset]
    have hv' : (V x).card = A.card := by unfold V;rw [card_map,card_smul_finset]
    have hh := node_root_certificate (σ x.1) (τ x.2) I (R x) (V x) c K g L H q J h₀ δ ε P B
      hin hout hfree hc hB hadm hzero hmiss (by rw [hv'];exact ht) hz ha hb hra hrb
      (by linarith) he hδ.le hs hLM hMK hMg hm (by rw [hr'];exact hn) hO
      (by rw [hr'];exact hf) (by rw [hr'];exact hf') (π x) (p x) (u x) true true h
    unfold R V at hh
    rw [sum_map,sum_map] at hh
    exact hh
  refine le_trans (b := ∑ x, nodeDesignMass F G x * (Q x:ℝ))
    (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hπ x).1 (hp x)) ?_
  refine designation_root_mean univ (nodeDesignMass F G) (fun x _ => hp x) hu
    (fun x => x.2 • D) (fun x => x.1 • A) univ univ _ _ _ _ v (fun y => c (ψ y))
    w (fun x => c (φ x)) β C d (a+b:ℕ) S α hβ hC hd (by exact_mod_cast hr) hS hα
    hy hx hY hX P δ L hP hδ (by positivity) hL hδP hlarge Q z (((a+b)*L:ℕ):ℤ)
    (by exact_mod_cast hz') (by exact_mod_cast hzL) (by push_cast;exact le_rfl)
    (fun x _ => by rw [Nat.cast_mul];exact (hπ x).2) ?_ hcost
  intro x hx' h
  exact hcert x hx' h

end Window.Pairs
