module

public import Joined.NodePriceNumeric
public import Joined.NodePriceVariance
public import Joined.NodeTreeDesign

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 6000000

open scoped Pointwise in
theorem node_priced_tree (q J : ℕ) (hq : 128 ≤ q) (hJ : 4 ≤ J) (h : ℝ) (hh : 2 < h) (hhp : h < 256/127) :
    ∃ (η κ C₂ θ : ℝ) (k₀ d₀ : ℕ), 0 < η ∧ 0 < κ ∧ 0 < C₂ ∧ 0 < θ ∧ 1 ≤ d₀ ∧
    ∀ {m N n r s t z k l : ℕ}
    (internal leaves : Finset RowVertex) (root : RowVertex) (left right : RowVertex → RowVertex)
    (htree : NodeLayout q (r%2) root internal leaves left right)
    (hroot : root ∈ internal) (hrows : root.1.card = r) (hg : 20 ≤ root.2)
    (hbalance : ∀ i ∈ internal.erase root, 5*i.1.card ≤ 3*r)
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
    (hslot : ∀ b : ℕ, r ≤ 3*b → 4*(s/b+1) ≤ g)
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
    (X Y : ℝ) (hxy : 0 ≤ X+Y) (hν : X+Y ≤ 1) (hν₀ : ((7*d₀:ℕ):ℝ)*(X+Y) ≤ 1/2)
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
    ∃ (σ : Equiv.Perm (Fin m) → Fin k ↪ Fin n) (τ : Equiv.Perm (Fin N) → Fin l ↪ Fin n),
      (∀ π, StrictMono (σ π) ∧ univ.map (σ π) = (π • Aᶜ).map φ) ∧
      (∀ ρ, StrictMono (τ ρ) ∧ univ.map (τ ρ) = (ρ • (univ.map label)ᶜ).map ψ) ∧
    ∀ (T₀ : ℝ) (goal : RowVertex → ℝ), 1 ≤ T₀ →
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
  obtain ⟨η,hη₀,tree⟩ := node_tree_design h hh hhp
  obtain ⟨κ,C₂,θ,k₀,d₀,hκ,h₂,hθ,hd₀,price⟩ := node_price_numeric q J hq (by omega)
  refine ⟨η,κ,C₂,θ,k₀,d₀,hη₀,hκ,h₂,hθ,hd₀,?_⟩
  intro m N n r s t z k l internal leaves root left right htree hroot hrows hg hbalance
    φ ψ I hφ hψ A M label T hM hT w v hw hv c K g L H h₀ δ ε P B hc hB
    hadm hzero ht hz hP he hδ hs hm hn hO hslot hzL hL β C d S α hβ hC hd hS hα
    hx hy hδP hlarge hH hed hMK hMg hcoef hbound hpos hK hsmall hη hr ha hb hφ' hψ' hi
    hss hε hcs hprefix X Y hxy hν hν₀ htx hty hk₀ hl₀ W₀ W₂ A₀ B₀ D₀ hW hA hB₀ hD₀
    hm' hn' hδ' hh₀ hj' hsi hbot hlog hgap hbs A₁ ha₁ he₁ t₁ V U R₀ hv₁ hv₂ hr₀
    hu₁ hu₂ hstrip E e
  obtain ⟨σ,τ,hord,hprice⟩ := price φ ψ A M (univ.map label) T ha hb hM hT w v hw hv
  have hσ (π) := And.intro (hord π 1).1 (hord π 1).2.2.1
  have hτ (ρ) := And.intro (hord 1 ρ).2.1 (hord 1 ρ).2.2.2.1
  refine ⟨σ,τ,hσ,hτ,?_⟩
  intro T₀ goal hT₀ E₀ W F G Q Ω R O avg hrootgap hleaf
  have hp : 0 ≤ e := by unfold e E R₀; positivity
  have hconst : 0 ≤ 96*A₀*Real.exp (D₀+1) := by positivity
  have hmul : 96*A₀*Real.exp (D₀+1)*B₀ = 96*(A₀*B₀)*Real.exp (D₀+1) := by ring
  have ht' := tree internal leaves root left right q htree hroot hrows hg hbalance φ ψ I hφ hψ
    A M label T hM hT w v hw hv σ τ hσ hτ c K g L H J h₀ δ ε P B hc hB hadm hzero ht hz
    (by linarith) he hδ hs hm hn hO hslot hzL hL β C d S α hβ hC.le hd (by linarith) hα
    hx hy hδP hlarge (by omega) hH hed hMK hMg hcoef hbound hpos hK hsmall hη B₀ T₀ e
    _ (by linarith) hT₀ hp hconst hJ goal hrootgap
  rw [← hmul]
  refine ht' ?_ hleaf
  intro i hi' hq'
  have hbr := hbalance i hi'
  obtain ⟨hdis,hu,hfork⟩ := htree.2.2.2.2.2.1 root hroot
  obtain ⟨_,_,hra,hrb⟩ := hfork.2.2.2.2.2.2.2.2.2 hg
  have hr' : r = (left root).1.card+(right root).1.card := by
    rw [← hrows,← hu,card_union_of_disjoint hdis]
  have hside := node_layout_side htree hroot i (mem_union_left _ (mem_of_mem_erase hi'))
    (mem_erase.mp hi').1
  obtain ⟨hQ,hsize,j,u,hj,hu',h₁,h₂'⟩ := node_pool_tilts label _ _ hdis (by omega)
    (by omega) (by omega) hslot T hT hprefix w v X Y htx hty i.1 hside _ rfl (by omega) hbr
  have hLH : L ≤ H := by rw [hH]; exact Nat.le_mul_of_pos_left L (by omega)
  have hkm : k ≤ m := by rw [← ha]; simpa using card_le_univ Aᶜ
  have hln : l ≤ N := by rw [← hb]; simpa using card_le_univ (univ.map label)ᶜ
  have hrk := node_pool_room (a:=k) (z:=0) hbr (by omega) hMK hLH (by simp)
  have hrg := node_pool_room hbr hO hMg hLH hsize
  have hv' := node_price_variance φ ψ I hφ hψ (by omega) (by omega : L < K)
    (by omega : L < g) (by omega) (by omega) c S hss
  have hcent : ∑ x, c (φ x) = 0 := by rw [← hφ,sum_map] at hi; exact hi
  have hcent' : ∑ x, c (ψ x) = 0 := by
    have hsum := sum_add_sum_compl I c
    rw [hi,hzero,zero_add,← hψ,sum_map] at hsum
    exact hsum
  have hout : Disjoint (univ.map ψ) I := by rw [hψ]; exact disjoint_compl_left
  have hxy' : 0 ≤ (i.1.card:ℝ)*X+i.1.card*Y := by rw [← mul_add]; exact mul_nonneg (Nat.cast_nonneg _) hxy
  have hresult := hprice _ hQ _ j u hj hu' I hφ.le hout hφ' hψ' c K g L H h₀ δ ε P C B
    hc hB hC hcoef hε hq' (by omega) (by omega) hrk.2.1 hrg.2.1 hrg.2.2.2 hk₀ hl₀
    hcent hcent' r hr (by omega) (by omega) W₀ W₂ A₁ D₀ S (X+Y) hW ha₁ hD₀ hm' hn'
    hP hS hcs hδ hδ' hh₀ hj' hpos hL hsi hbot hlog he₁ hgap hbs hv' hxy hν hν₀
    _ _ hxy' (by rw [← mul_add])
    (fun a h₁' h₂'' => h₁ a ((Nat.mul_le_mul_left _ (by omega)).trans h₁')
      (h₂''.trans (Nat.mul_le_mul_left _ (by omega))))
    (fun a h₁' h₂'' => h₂' a ((Nat.mul_le_mul_left _ (by omega)).trans h₁')
      (h₂''.trans (Nat.mul_le_mul_left _ (by omega))))
    hv₁ hv₂ hr₀ hu₁ hu₂ hstrip
  refine hresult.trans (add_le_add (le_of_eq ?_) le_rfl)
  unfold A₁
  ring

end Window.Pairs
