module

public import Joined.NodeLayoutBound
public import Joined.NodeLayoutPools
public import Joined.NodeRootMean

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 5000000

open scoped Pointwise in
theorem node_tree_design (h : ℝ) (hh : 2 < h) (hhp : h < 256/127) :
    ∃ η : ℝ, 0 < η ∧ ∀ {m N n r s t z k l : ℕ}
    (internal leaves : Finset RowVertex) (root : RowVertex) (left right : RowVertex → RowVertex)
    (q : ℕ) (htree : NodeLayout q (r%2) root internal leaves left right)
    (hroot : root ∈ internal) (hrows : root.1.card = r) (hg : 20 ≤ root.2)
    (hbalance : ∀ i ∈ internal.erase root, 5*i.1.card ≤ 3*r)
    (φ : Fin m ↪ Fin n) (ψ : Fin N ↪ Fin n)
    (I : Row n) (hφ : univ.map φ = I) (hψ : univ.map ψ = Iᶜ)
    (A M : Row m) (label : Fin s ↪ Fin N) (T : Row N) (hM : M ⊆ A) (hT : T ⊆ univ.map label)
    (w : Fin m → ℝ) (v : Fin N → ℝ) (hw : ∀ x, 0 < w x) (hv : ∀ x, 0 < v x)
    (σ : Equiv.Perm (Fin m) → Fin k ↪ Fin n) (τ : Equiv.Perm (Fin N) → Fin l ↪ Fin n)
    (hσ : ∀ π, StrictMono (σ π) ∧ univ.map (σ π) = (π • Aᶜ).map φ)
    (hτ : ∀ ρ, StrictMono (τ ρ) ∧ univ.map (τ ρ) = (ρ • (univ.map label)ᶜ).map ψ)
    (c : Fin n → ℝ) (K g L H J : ℕ) (h₀ δ ε P : ℝ) (B : Family n)
    (hc : NodeScore I c) (hB : Shifted B)
    (hadm : ∀ U : Fin r → Row n, (∀ i, U i ∈ B) →
      t ≤ (univ.filter fun x => ∀ i, x ∉ U i).card)
    (hzero : ∑ i, c i = 0) (ht : A.card+z = t) (hz : J*r/q < z)
    (hP : 1 ≤ P) (he : 0 ≤ ε) (hδ : 0 < δ) (hs : ε*P+h₀ ≤ δ*P/10)
    (hm : k = r*K+z) (hn : l+z+2*s = r*g) (hO : 4*(r*g) ≤ 5*l)
    (hslot : ∀ b : ℕ, r ≤ 3*b → 4*(s/b+1) ≤ g)
    (hzL : z ≤ r*L) (hL : (L:ℝ) ≤ P^2)
    (β C d S α : ℝ) (hβ : 0 < β) (hC : 0 ≤ C) (hd : 0 ≤ d) (hS : 0 < S) (hα : 0 ≤ α)
    (hx : DesignationData univ M.card (A.card-M.card) w (fun x => c (φ x)) β C d r S α)
    (hy : DesignationData univ T.card (s-T.card) v (fun y => c (ψ y)) β C d r S α)
    (hδP : 40 ≤ δ*P) (hlarge : 12 ≤ (δ/40)^3*P)
    (hq : 20 ≤ q) (hH : H = 10*q*L) (hed : ε ≤ δ/(100*q)) (hMK : 8*H ≤ K) (hMg : 8*H ≤ g)
    (hcoef : ∀ x, |c x| ≤ C) (hbound : 2*C+1 ≤ δ*P/(20*q))
    (hpos : 0 < H) (hK : 8000 ≤ K) (hsmall : δ*P-h₀ ≤ L/2)
    (hη : (2+(H:ℝ)+L)/K ≤ η)
    (B₀ T₀ e A₀ : ℝ) (hB₀ : 0 ≤ B₀) (hT₀ : 1 ≤ T₀) (he' : 0 ≤ e)
    (hA : 0 ≤ A₀) (hJ : 4 ≤ J) (goal : RowVertex → ℝ),
    let E₀ := Real.exp (2*C)
    let W := 8*E₀^2/β*(1+2)*2 + 2*(2:ℝ)^2*E₀^2
    let F (π : Equiv.Perm (Fin m)) := ∏ x ∈ π • M, w x
    let G (ρ : Equiv.Perm (Fin N)) := ∏ y ∈ ρ • T, v y
    let Q := nodeRecipients label (left root).1 (right root).1
    let Ω := Equiv.Perm (Fin m) × Equiv.Perm (Fin N)
    let R (i : RowVertex) (x : Ω) := (x.2 • Q i.1).map ψ
    let O (x : Ω) := nodeOrder (σ x.1) (τ x.2) I c K g L H q J h₀ δ ε P B
    let avg (f : Ω → ℝ) := ∑ x, nodeDesignMass F G x*f x
    W*d*(1+α*S^2) ≤ δ*P/20 →
    (∀ i ∈ internal.erase root, q ≤ i.1.card → let b := (i.1.card:ℝ)
      avg (fun x => nodeCost (σ x.1) (τ x.2) I (R i x) c K g L H q J h₀ δ ε P B i.1.card)
        ≤ A₀*q^2*B₀/(δ^2*b^(J-1)) + e*(q/b)^3) →
    (∀ i ∈ leaves, let t : ℝ := if i.1.card = 3 then 16 else 3
      let W := if i.1.card = 3 then P else S
      ∃ p : Ω → AdjacentRankCap,
        goal i ≤ avg (fun x => nodeEval (O x) (R i x) i.1.card (p x) (fun z => (z:ℝ))) ∧
        avg (fun x => nodeEval (O x) (R i x) i.1.card (p x) (fun z => |(z:ℝ)|^t)) ≤ T₀*W^t) →
    let D := A₀*B₀/(δ^2*(q:ℝ)^(J-3))+e
    let V := (92/3 : ℝ)*((2*(H:ℝ))^(h-1)*((q:ℝ)^3*D))^(2/h)/q
    let C₁ := 130*completedMergerMeanError 2300000 h
    (∑ i ∈ leaves, goal i)/r ≤ (z:ℝ)/r + 5*D +
      C₁/K * (8 * 2^(q+2)) * (5*V + (4*(1+1/260)*T₀)*(S^2 + P^2/r)) := by
  obtain ⟨η,hη',bound⟩ := node_layout_bound h hh hhp
  refine ⟨η,hη',?_⟩
  intro m N n r s t z k l internal leaves root left right q htree hroot hrows hg hbalance
    φ ψ I hφ hψ A M label T hM hT w v hw hv σ τ hσ hτ c K g L H J h₀ δ ε P B hc hB
    hadm hzero ht hz hP he hδ hs hm hn hO hslot hzL hL β C d S α hβ hC hd hS hα
    hx hy hδP hlarge hq hH hed hMK hMg hcoef hbound hpos hK hsmall hη B₀ T₀ e A₀
    hB₀ hT₀ he' hA hJ goal E₀ W F G Q Ω R O avg hgap hprice hleaf
  obtain ⟨hdis,hu,hfork⟩ := htree.2.2.2.2.2.1 root hroot
  obtain ⟨ha,hb,hra,hrb⟩ := hfork.2.2.2.2.2.2.2.2.2 hg
  let a := (left root).1.card
  let b := (right root).1.card
  have hr : r = a+b := by rw [← hrows,← hu,card_union_of_disjoint hdis]
  have hr₀ : 0 < r := by unfold a b at hr;omega
  have hsl := hslot a (by unfold a b at *;omega)
  have hsr := hslot b (by unfold a b at *;omega)
  have hin (π) : univ.map (σ π) ⊆ I := by
    rw [(hσ π).2,← hφ];exact map_subset_map.mpr (subset_univ _)
  have hout : Disjoint (univ.map ψ) I := by rw [hψ];exact disjoint_compl_left
  have pool (x : Ω) := node_layout_pools htree hroot label hsl hsr ψ x.2 (σ x.1) (τ x.2)
    I (hin _) hout (hτ _).2
  have hrg : 8 ≤ r*g := by nlinarith
  obtain ⟨hpos',hunit,_⟩ := node_design_mass F G (fun _ => prod_pos fun _ _ => hw _)
    (fun _ => prod_pos fun _ _ => hv _)
  refine bound internal leaves root left right q htree hroot hrows hbalance univ
    (nodeDesignMass F G) (fun x _ => hpos' x) hunit hr₀ (fun x => σ x.1) (fun x => τ x.2)
    I R c K g L H J h₀ δ ε P B (fun x => hin _) (fun x => (hσ _).1) (fun x => (hτ _).1)
    hc hB (by omega) hH (by linarith) he hed hMK hMg (by omega) hO hrg C hC hcoef hbound
    hpos hK hsmall hη S B₀ T₀ e A₀ ((z:ℝ)/r) hS.le hB₀ hT₀ he' hA hJ goal ?_ ?_ hprice hleaf
  · intro x i hi
    obtain ⟨h₁,h₂,h₃,h₄⟩ := (pool x).2.2.2 i hi
    exact ⟨h₁,h₂,h₃,h₄,(pool x).2.2.1 i⟩
  · intro p u
    have hsize (j : ℕ) (hj : 0 < j) (h : 4*(s/j+1) ≤ g) : 4*s ≤ j*g := by
      have h₁ := Nat.mod_add_div s j
      have h₂ := Nat.mod_lt s hj
      have h₃ := Nat.mul_le_mul_left j h
      nlinarith
    have hf := hsize a (by unfold a;omega) hsl
    have hf' := hsize b (by unfold b;omega) hsr
    have hcard : (univ.map label).card = s := by simp
    have hn' : l+z = (a*g-(univ.map label).card)+(b*g-(univ.map label).card) := by
      rw [hr,add_mul] at hn
      omega
    have hLM : 4*L ≤ H := by nlinarith
    have top := node_root_mean (a := a) (b := b) (z := z) φ ψ I hφ hψ A M (univ.map label) T
      hM hT w v hw hv σ τ (fun π => (hσ π).2) (fun ρ => (hτ ρ).2) c K g L H q J h₀ δ ε P B
      hc hB (hr ▸ hadm) hzero ht (hr ▸ hz) ha hb hra hrb hP he hδ hs hLM hMK hMg
      (hr ▸ hm) hn' (hr ▸ hO) (by rw [hcard];exact hf) (by rw [hcard];exact hf')
      (hr ▸ hzL) hL β C d S α hβ hC hd hS hα (hr ▸ hx) (by rw [hcard,← hr];exact hy)
      hδP hlarge p u hgap
    have h₁ (x : Ω) : R (left root) x = (x.2 • univ.map label).map ψ := (pool x).1
    have h₂ (x : Ω) : R (right root) x = (x.2 • univ.map label).map ψ := (pool x).2.1
    dsimp only
    simp only [h₁,h₂,mul_div_cancel₀ _ (show (r:ℝ) ≠ 0 by positivity)]
    exact top

end Window.Pairs
