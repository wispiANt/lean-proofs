module

public import Joined.NodeCutoffMoments
public import Joined.NodeLayout
public import Joined.NodeLeafBiasLaw
public import Joined.NodeLeafMoments
public import Joined.NodePricedTree

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 6000000

open scoped Pointwise in
theorem node_weighted_tree (q J : ℕ) (hq : 128 ≤ q) (hJ : 4 ≤ J) (h : ℝ) (hh : 2 < h) (hhp : h < 256/127) :
    ∃ (η κ C₂ θ : ℝ) (k₀ d₀ : ℕ), 0 < η ∧ 0 < κ ∧ 0 < C₂ ∧ 0 < θ ∧ 1 ≤ d₀ ∧
    ∀ {m N n r s t z k l : ℕ}
    (heven : q%2 = 0) (hqr : q ≤ r/q)
    (φ : Fin m ↪ Fin n) (ψ : Fin N ↪ Fin n)
    (I : Row n) (hφ : univ.map φ = I) (hψ : univ.map ψ = Iᶜ)
    (A M : Row m) (label : Fin s ↪ Fin N) (T : Row N) (hM : M ⊆ A) (hT : T ⊆ univ.map label)
    (w : Fin m → ℝ) (v : Fin N → ℝ) (hw : ∀ x, 0 < w x) (hv : ∀ x, 0 < v x)
    (c : Fin n → ℝ) (K g L H : ℕ) (h₀ δ ε P : ℝ) (B : Family n)
    (hc : NodeScore I c) (hB : Shifted B)
    (hadm : ∀ U : Fin r → Row n, (∀ i, U i ∈ B) →
      t ≤ (univ.filter fun x => ∀ i, x ∉ U i).card)
    (hzero : ∑ i, c i = 0) (ht : A.card+z = t) (hz : J*r/q < z)
    (hP : 8 ≤ P) (he : 0 ≤ ε) (hδ : 0 < δ) (hs : ε*P+h₀ ≤ δ*P/10)
    (hm : k = r*K+z) (hn : l+z+2*s = r*g) (hO : 4*(r*g) ≤ 5*l)
    (W₁ : ℝ) (hholes : A.card ≤ r*W₁) (hreps : s ≤ r*W₁)
    (hslot : ∀ b : ℕ, r ≤ 3*b → 4*(s/b+1) ≤ g ∧ (↑(s/b+1:ℕ):ℝ) ≤ W₁)
    (hzL : z ≤ r*L) (hL : (L:ℝ) ≤ P^2)
    (β C d S α : ℝ) (hβ : 0 < β) (hC : 0 < C) (hd : 0 ≤ d) (hS : 1 ≤ S) (hα : 0 ≤ α)
    (hx : DesignationData univ M.card (A.card-M.card) w (fun x => c (φ x)) β C d r S α)
    (hy : DesignationData univ T.card (s-T.card) v (fun y => c (ψ y)) β C d r S α)
    (hδP : 40 ≤ δ*P) (hlarge : 12 ≤ (δ/40)^3*P)
    (hH : H = 10*q*L) (hed : ε ≤ δ/(100*q)) (hMK : 8*H ≤ K) (hMg : 8*H ≤ g)
    (hcoef : ∀ x, |c x| ≤ C) (hbound : 2*C+1 ≤ δ*P/(20*q))
    (hpos : 0 < H) (hK : 8000 ≤ K) (hsmall : δ*P-h₀ ≤ L/2)
    (hη : (2+(H:ℝ)+L)/K ≤ η)
    (hr : 8 ≤ r) (ha : Aᶜ.card = k) (hb : (univ.map label)ᶜ.card = l)
    (hφ' : StrictMono φ) (hψ' : StrictMono ψ) (hi : ∑ i ∈ I, c i = 0)
    (hss : ∑ x, c x^2 ≤ r*S^2) (hε : 2*C ≤ ε*P/2) (hcs : C ≤ S)
    (hprefix : T = (univ.filter fun j : Fin s => j.val < T.card).map label)
    (X Y : ℝ) (hxy : 0 ≤ X+Y) (hν : X+Y ≤ 1/2) (hcount : ((H:ℝ)+L)*(2*(X+Y)) ≤ 1) (hν₀ : ((7*d₀:ℕ):ℝ)*(X+Y) ≤ 1/2)
    (htx : NodeCyclicTilt r K H M.card w X) (hty : NodeCyclicTilt r g H T.card v Y)
    (hk₀ : k₀ ≤ K-L) (hl₀ : k₀ ≤ g-L)
    (W₀ W₂ A₀ B₀ D₀ : ℝ) (hW : 0 ≤ W₀) (hA : 0 ≤ A₀) (hB₀ : 1 ≤ B₀) (hD₀ : 1 ≤ D₀)
    (hm' : |(m:ℝ)-r*K| ≤ r*W₀) (hn' : |(N:ℝ)-r*g| ≤ r*W₂)
    (hδ' : δ ≤ 1/20) (hh₀ : |h₀| ≤ P/64) (hj' : 2*C*J ≤ δ*P/(20*q))
    (hsi : L*(2*C) ≤ 16*S^2) (hbot : 128*(Real.log (4*H*P^4)+2)*S^2 ≤ (L:ℝ)^2)
    (hlog : 2*d₀ ≤ Real.log P) (hgap : 64*(D₀+1)*S^2 ≤ θ*P^2) (hbs : D₀*S^2 ≤ P^2),
    let A₁ := A₀*q^2/δ^2*B₀
    1 ≤ A₁ → A₁*Real.exp (100*(D₀+1)+1) ≤ Real.exp (Real.log P/4) →
    let t := δ*P/(20*q)
    let V := 16*S^2+8*C^2*Real.log P
    let U := S*(4+4*Real.log P)
    let R₀ := ((7*d₀:ℕ):ℝ)
    2*V ≤ κ*t^2 → 8*R₀*V ≤ t^2 → 4*R₀ ≤ Real.exp (Real.log P/2) →
    4*R₀*(W₀+L)*U ≤ P*K → 4*R₀*(W₂+L)*U ≤ P*g →
    (∀ i ∈ Ioc (-(L:ℤ)) L, |(i:ℝ)| ≤ P*Real.sqrt (Real.log P) →
      let k := ((K:ℤ)+i).toNat;
      let l := ((g:ℤ)-i).toNat;
      density (productSlice m N k l) (· ∈ nodeStrip φ ψ I c K k l h₀ t (4*P) B) ≤
        A₁/P*Real.exp (D₀*(i/P)^2)) →
    let E := 6*(8*R₀^2+16*R₀*C₂)*(A₁*Real.exp (100*(D₀+1)+1)*Real.exp (-(Real.log P)/2)^θ) +
      12*R₀*A₁*Real.exp 1*(S/P) + 2*L*(2*(2*R₀*(2/P^4)+1/P^4)+2*R₀*(X+Y))
    let e := 16/P^4+R₀^3*E
    ∀ (H₁ : ℝ) (A' : Row m) (B' : Row N), A'.card = K → B'.card = g →
    (∀ Z : (Equiv.Perm (Fin m) × Equiv.Perm (Fin N)) → ℤ,
      (∀ x, Z x ∈ Icc (-(H:ℤ)) L ∧ ∀ i ∈ Ioc (-(H:ℤ)) L,
        i ≤ Z x ↔ embedParts φ ψ (trialRead A' B' true m N x i) ∈ modifiedRows I c K h₀ δ ε P B) →
      (𝔼 x, ((Z x).natAbs:ℝ)^16) ≤ H₁*S^16 ∧ (𝔼 x, ((Z x).natAbs:ℝ)^32) ≤ H₁*S^32) →
    let root : RowVertex := (range r,r/q)
    ∃ internal leaves left right, NodeLayout q (r%2) root internal leaves left right ∧
      (∀ f : ℕ → ℝ, (∑ j ∈ leaves, ∑ x ∈ j.1, f x) = ∑ x ∈ range r, f x) ∧
    ∃ (σ : Equiv.Perm (Fin m) → Fin k ↪ Fin n) (τ : Equiv.Perm (Fin N) → Fin l ↪ Fin n),
      (∀ π, StrictMono (σ π) ∧ univ.map (σ π) = (π • Aᶜ).map φ) ∧
      (∀ ρ, StrictMono (τ ρ) ∧ univ.map (τ ρ) = (ρ • (univ.map label)ᶜ).map ψ) ∧
    let E₀ := Real.exp (2*C)
    let W := 8*E₀^2/β*(1+2)*2 + 2*(2:ℝ)^2*E₀^2
    let F (π : Equiv.Perm (Fin m)) := ∏ x ∈ π • M, w x
    let G (ρ : Equiv.Perm (Fin N)) := ∏ y ∈ ρ • T, v y
    let Q := nodeRecipients label (left root).1 (right root).1
    let Ω := Equiv.Perm (Fin m) × Equiv.Perm (Fin N)
    let R (i : RowVertex) (x : Ω) := (x.2 • Q i.1).map ψ
    let O (x : Ω) := nodeOrder (σ x.1) (τ x.2) I c K g L H q J h₀ δ ε P B
    let avg (f : Ω → ℝ) := ∑ x, nodeDesignMass F G x*f x
    let slots (V : Finset ℕ) (x : Ω) := (x.2 • Q V).map ψ
    let z₁ (i : ℕ) := (Q {i}).card
    (∀ x, 0 ≤ nodeDesignMass F G x) ∧ (∑ x, nodeDesignMass F G x) = 1 ∧
    (∀ i ∈ leaves,
      NodeLeafPools (fun x : Ω => σ x.1) (fun x => τ x.2) I slots i.1 z₁ g r W₁ ∧
      NodeLeafBias (nodeDesignMass F G) (fun x => σ x.1) (fun x => τ x.2)
        slots i.1 c K g L H h₀ ε P (2*Real.exp 6*(Real.exp 1+Real.exp (576*Real.exp (12*C)))) ∧
      NodeLeafMoments (nodeDesignMass F G) (fun x => σ x.1) (fun x => τ x.2)
        slots i.1 z₁ K g L H (modifiedRows I c K h₀ δ ε P B) (2*H₁+1) S) ∧
    ∀ (T₀ : ℝ) (goal : RowVertex → ℝ), 1 ≤ T₀ →
    W*d*(1+α*S^2) ≤ δ*P/20 →
    (∀ i ∈ leaves, let t : ℝ := if i.1.card = 3 then 16 else 3
      let W := if i.1.card = 3 then P else S
      ∃ p : Ω → AdjacentRankCap,
        goal i ≤ avg (fun x => nodeEval (O x) (R i x) i.1.card (p x) (fun z => (z:ℝ))) ∧
        avg (fun x => nodeEval (O x) (R i x) i.1.card (p x) (fun z => |(z:ℝ)|^t)) ≤ T₀*W^t) →
    let D := 96*(A₀*B₀)*Real.exp (D₀+1)/(δ^2*(q:ℝ)^(J-3))+e
    let V := (92/3 : ℝ)*((2*(H:ℝ))^(h-1)*((q:ℝ)^3*D))^(2/h)/q
    let C₁ := 130*completedMergerMeanError 2300000 h
    (∑ i ∈ leaves, goal i)/r ≤ (z:ℝ)/r + 5*D +
      C₁/K * (8 * 2^(q+2)) * (5*V + (4*(1+1/260)*T₀)*(S^2 + P^2/r)) := by
  obtain ⟨η,κ,C₂,θ,k₀,d₀,hη₀,hκ,h₂,hθ,hd₀,tree⟩ := node_priced_tree q J hq hJ h hh hhp
  refine ⟨η,κ,C₂,θ,k₀,d₀,hη₀,hκ,h₂,hθ,hd₀,?_⟩
  intro m N n r s t z k l heven hqr φ ψ I hφ hψ A M label T hM hT w v hw hv c K g L H h₀ δ ε P B hc hB
    hadm hzero ht hz hP he hδ hs hm hn hO W₁ hholes hreps hslot hzL hL β C d S α hβ hC hd hS hα
    hx hy hδP hlarge hH hed hMK hMg hcoef hbound hpos hK hsmall hη hr ha hb hφ' hψ' hi
    hss hε hcs hprefix X Y hxy hν hcount hν₀ htx hty hk₀ hl₀ W₀ W₂ A₀ B₀ D₀ hW hA hB₀ hD₀
    hm' hn' hδ' hh₀ hj' hsi hbot hlog hgap hbs A₁ ha₁ he₁ t₁ V U R₀ hv₁ hv₂ hr₀
    hu₁ hu₂ hstrip E e H₁ A' B' ha' hb' hmom root
  obtain ⟨internal,leaves,left,right,htree,hroot,hbalance,_,_,_,_,hsum⟩ :=
    node_layout r q (by omega) heven hqr
  have hrows : root.1.card = r := card_range _
  have hg : 20 ≤ root.2 := le_trans (by omega : 20 ≤ q) hqr
  obtain ⟨σ,τ,hσ,hτ,htotal⟩ := tree internal leaves root left right htree hroot hrows hg hbalance
    φ ψ I hφ hψ A M label T hM hT w v hw hv c K g L H h₀ δ ε P B hc hB hadm hzero ht hz hP he hδ
    hs hm hn hO (fun b h => (hslot b h).1) hzL hL β C d S α hβ hC hd hS hα hx hy hδP hlarge hH hed
    hMK hMg hcoef hbound hpos hK hsmall hη hr ha hb hφ' hψ' hi hss hε hcs hprefix X Y hxy
    (hν.trans (by norm_num)) hν₀ htx hty hk₀ hl₀ W₀ W₂ A₀ B₀ D₀ hW hA hB₀ hD₀ hm' hn' hδ' hh₀
    hj' hsi hbot hlog hgap hbs ha₁ he₁ hv₁ hv₂ hr₀ hu₁ hu₂ hstrip
  refine ⟨internal,leaves,left,right,htree,hsum,σ,τ,hσ,hτ,?_⟩
  intro E₀ W F G Q Ω R O avg slots z₁
  obtain ⟨hmass,hunit,_⟩ := node_design_mass F G (fun _ => prod_pos fun _ _ => hw _)
    (fun _ => prod_pos fun _ _ => hv _)
  refine ⟨hmass,hunit,?_,htotal⟩
  intro i hi'
  have hcard := (htree.2.1 i hi').1
  have hne : i ≠ root := by intro heq;rw [heq,hrows] at hcard;omega
  have hside := node_layout_side htree hroot i (mem_union_right _ hi') hne
  obtain ⟨hdis,hu,hfork⟩ := htree.2.2.2.2.2.1 root hroot
  obtain ⟨_,_,hra,hrb⟩ := hfork.2.2.2.2.2.2.2.2.2 hg
  have hr' : r = (left root).1.card+(right root).1.card := by
    rw [← hrows,← hu,card_union_of_disjoint hdis]
  have hl : r ≤ 3*(left root).1.card := by change r = (left root).1.card+(right root).1.card at hr';omega
  have hr'' : r ≤ 3*(right root).1.card := by omega
  refine ⟨node_leaf_pools φ ψ I hφ hψ A label σ τ (fun π => (hσ π).2) (fun ρ => (hτ ρ).2)
    _ _ i.1 hdis (by omega) hl hr'' hside W₁ hholes hreps hslot,?_⟩
  have hLH : L ≤ H := by rw [hH]; exact Nat.le_mul_of_pos_left L (by omega)
  have hkm : k ≤ m := by rw [← ha]; simpa using card_le_univ Aᶜ
  have hln : l ≤ N := by rw [← hb]; simpa using card_le_univ (univ.map label)ᶜ
  have hrk := node_pool_room (b:=1) (r:=r) (a:=k) (z:=0) (by omega) (by omega) hMK hLH (by simp)
  have hrg := node_pool_room (b:=1) (z:=0) (by omega) hO hMg hLH (by simp)
  simp only [one_mul] at hrk hrg
  have hout : Disjoint (univ.map ψ) I := by rw [hψ];exact disjoint_compl_left
  obtain ⟨hm₁,hm₂⟩ := node_cutoff_moments φ ψ I hφ.le hout c K g L H h₀ δ ε P B hc hB
    A' B' ha' hb' (by omega) (by omega) (hrk.2.1.trans hkm) (hrg.1.trans hln) H₁ S hmom
  have hc₁ : ∑ x, c (φ x) = 0 := by rw [← hφ,sum_map] at hi;exact hi
  have hc₂ : ∑ x, c (ψ x) = 0 := by
    have hsum := sum_add_sum_compl I c
    rw [hi,hzero,zero_add,← hψ,sum_map] at hsum
    exact hsum
  have hss' : ∑ x, c x^2 ≤ r*P^2 := hss.trans (mul_le_mul_of_nonneg_left
    ((le_mul_of_one_le_left (sq_nonneg S) hD₀).trans hbs) (by positivity))
  have hgap' : h₀+ε*P ≤ P := by linarith only [hs,mul_le_mul_of_nonneg_right hδ' (show 0 ≤ P by linarith only [hP]),hP]
  refine ⟨node_leaf_bias φ ψ A M label T ha hb hM hT w v hw hv σ τ
    (fun π ρ => ⟨(hσ π).1,(hτ ρ).1,(hσ π).2,(hτ ρ).2⟩) K g L H hLH hMK hMg
    (by omega) hO hr _ _ hdis hl hr'' (fun b h => (hslot b h).1) hprefix X Y htx hty
    (hν.trans (by norm_num)) hpos i.1 hside I hφ hψ c P h₀ ε C (by linarith only [hP])
    hgap' hC.le hcoef hss' hc₁ hc₂,?_⟩
  exact node_leaf_moments φ ψ A M label T ha hb hM hT w v hw hv σ τ
    (fun π ρ => ⟨(hσ π).1,(hτ ρ).1,(hσ π).2,(hτ ρ).2⟩) K g L H hLH hMK hMg
    (by omega) hO hr _ _ hdis hl hr'' (fun b h => (hslot b h).1) hprefix X Y S H₁ hS
    hxy htx hty hν hcount i.1 hside _ hm₁ hm₂

end Window.Pairs
