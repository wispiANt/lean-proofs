module

public import Joined.Tree.DesignatedForestRoom

@[expose] public section

open Finset Window WindowMerge
open scoped BigOperators Pointwise

namespace WindowTree

/-- Read the first marked repeat slots before continuing the same
cycle with ordinary repeats. -/
def designatedMarkedSlots {N slots : ℕ} (label : Fin slots ↪ Fin N) (marks : ℕ) : Row N :=
  (univ.filter (fun i : Fin slots => i.val < marks)).map label

/-- Normalized weights of the joint uniform-design experiment. -/
noncomputable def markedForestWeight {m N : ℕ} (M : Row m) (T : Row N)
    (w : Fin m → ℝ) (u : Fin N → ℝ) (p : OrderPair m N) : ℝ :=
  let W (π : Equiv.Perm (Fin m)) := ∏ x ∈ π • M,w x
  let Z (ρ : Equiv.Perm (Fin N)) := ∏ x ∈ ρ • T,u x
  W p.1*Z p.2/((∑ π, W π)*(∑ ρ, Z ρ))

/-- The actual design permutation maps each repeat slot separately
from the free outside order. -/
def realizedRepeatEmbedding {N n slots : ℕ} (label : Fin slots ↪ Fin N)
    (ρ : Equiv.Perm (Fin N)) (τ : Fin N ↪ Fin n) : Fin slots ↪ Fin n :=
  label.trans (ρ.toEmbedding.trans τ)

private theorem realized_repeat_embedding_image {N n slots : ℕ} (label : Fin slots ↪ Fin N)
    (ρ : Equiv.Perm (Fin N)) (τ : Fin N ↪ Fin n) :
    univ.map (realizedRepeatEmbedding label ρ τ) = (ρ • univ.map label).map τ := by
  rw [← image_smul]
  change univ.map (label.trans (ρ.toEmbedding.trans τ)) = ((univ.map label).image (ρ.toEmbedding : Fin N → Fin N)).map τ
  simp only [← map_eq_image,map_map,Function.Embedding.trans_assoc]

set_option maxHeartbeats 1250000 in
/-- The forest with real cyclic designations. The two actual
designation choices, root budgets, child geometry and original row
means are built from the same weighted experiment. -/
theorem actual_marked_cyclic_forest_mean_of_size {a : Parameters} {m N slots z uFree : ℕ}
    (A M : Row m) (hM : M ⊆ A) (label : Fin slots ↪ Fin N) (marks : ℕ)
    (σ : Fin m ↪ Fin a.n) (τ : Fin N ↪ Fin a.n)
    (hσ : StrictMono σ) (hτ : StrictMono τ) (hd : Disjoint (univ.map σ) (univ.map τ))
    (hsep : ∀ x ∈ univ.map σ, ∀ y ∈ univ.map τ, x < y)
    (hcover : univ.map σ ∪ univ.map τ = (univ : Row a.n))
    (E : CompletedOrderData (m-A.card) uFree a.n)
    (hfreeLen : uFree = N-(univ.map label).card)
    (hF : Admissible a E.family) (hshift : Shifted E.family)
    (hm : m = a.r*E.K+a.t) (hN : N+a.t+a.u.toNat = a.r*E.g)
    (hH : A.card+z = a.t) (hR : slots+z = a.t+a.u.toNat)
    (hON : 19*(a.r*E.g) ≤ 20*N) (hgz : 20 ≤ E.g)
    (hz : 2 ≤ z) (hz' : z = E.J*a.r/E.q+1) (hrow : E.K+E.g = a.d)
    (t s : MergeShape) (hr : t.rows+s.rows = a.r) (hr₀ : 0 < a.r)
    (ht : 5*t.rows ≤ 3*a.r) (hs : 5*s.rows ≤ 3*a.r)
    (hL : 0 < E.L) (hMW : E.M = 4*E.q*E.L) (hclip : 20*E.L ≤ E.M) (hq : 2 ≤ E.q)
    (hMK : 8*E.M ≤ E.K) (hMg : 8*E.M ≤ E.g) (hrg : 8 ≤ a.r*E.g) (hlarge : 8000 ≤ E.K)
    (htree : CompletedNodesFit E.q a.r t) (hstree : CompletedNodesFit E.q a.r s)
    (hdepth : CompletedDepthFit E.q t) (hsdepth : CompletedDepthFit E.q s)
    (hgt : GroupBranchGrowth E.q t) (hgs : GroupBranchGrowth E.q s)
    (w : Fin m → ℝ) (u : Fin N → ℝ) (hw : ∀ x, 0 < w x) (hu : ∀ x, 0 < u x)
    (h B : ℝ) (hh : 2 < h) (hhp : h < 256/127)
    (hsmall : let C := 2300000/(E.K : ℝ)
      let U := 2+(E.M : ℝ)+E.L
      completedMergerPowerError C U h ≤ 1/100 ∧ completedMergerPowerError C U 2 ≤ 1/10 ∧
        completedMergerMeanError C h*U ≤ 1/100) :
    let T := designatedMarkedSlots label marks
    let μ := markedForestWeight M T w u
    let E' (p : OrderPair m N) := E.withOrders (realizedFreeEmbedding A p.1 σ)
      ((Fin.castLEEmb hfreeLen.le).trans
        (realizedFreeEmbedding (univ.map label) p.2 τ))
    let rep (p : OrderPair m N) := realizedRepeatEmbedding label p.2 τ
    let failure (j : ℕ) (v : MergeShape) := ∑ p, μ p*designatedFailure (E' p)
      (designatedForestNode (rep p) t s j v) v.rows
    let C := 120*(1+(1/260 : ℝ))*(E.M : ℝ)^2
    let base := (1+(1/260 : ℝ))*((E.q : ℝ)+1)*((E.M : ℝ)+E.L)^2
    let charge := 2*C
    let D₀ := (230*(E.M : ℝ)^2/E.K)*((E.q : ℝ)+1)^2
    let D₁ := 2300000*(4*(1+1/(h/2-1)))^2 * 4*(base+2*charge)/(2*(1/260 : ℝ)*E.K)
    (∀ j v, designatedForestFits t s j v → CompletedNodesFit E.q a.r v →
      C*(v.rows : ℝ)^2*(failure j v)^(2/h : ℝ) ≤ charge*v.rows) →
    (∀ V : MergeShape, (V = t ∨ V = s) → ∀ p : List (ℕ × MergeShape),
      p.map Prod.snd ∈ completedBranches V → (∀ x ∈ p, designatedForestFits t s x.1 x.2) →
      (∑ i ∈ range p.length, failure (p.getD i (0,.leaf 0)).1 (p.getD i (0,.leaf 0)).2) ≤ B) →
    (∑ j ∈ range a.r, ∑ p, μ p*(𝔼 π,
      (designatedClippedCutoff (E' p) (fun _ : Fin 1 => designatedForestSingle (rep p) t s j) π : ℝ)))/(a.r : ℝ) ≤
      (E.J : ℝ)/E.q+
        ((max D₀ D₁)*(E.q : ℝ)^(-83/200 : ℝ)/(1-(5/4 : ℝ)^(-83/200 : ℝ))+2*E.M*B) := by
  intro T μ E' rep failure C base charge D₀ D₁ hcharge hbranch
  let S := (univ : Finset (OrderPair m N))
  let B₀ := univ.map label
  have hB₀ : B₀.card = slots := by simp [B₀]
  let σ' (p : OrderPair m N) := realizedFreeEmbedding A p.1 σ
  let τ' (p : OrderPair m N) := (Fin.castLEEmb hfreeLen.le).trans
    (realizedFreeEmbedding B₀ p.2 τ)
  let hp (p : OrderPair m N) := (p.1 • A).map σ
  let rp (p : OrderPair m N) := (p.2 • B₀).map τ
  let recipient (p : OrderPair m N) (j : ℕ) (v : MergeShape) := designatedForestNode (rep p) t s j v
  let leafRows (j extra : ℕ) (p : OrderPair m N) (i : Fin (extra+1)) := designatedForestSingle (rep p) t s (j+i.val)
  have hτ' (p : OrderPair m N) : univ.map (τ' p) = univ.map (realizedFreeEmbedding B₀ p.2 τ) := by
    unfold τ'
    rw [← map_map]
    have he : (univ : Row uFree).map (Fin.castLEEmb hfreeLen.le) = univ :=
      eq_of_subset_of_card_le (subset_univ _) (by simp only [card_map,card_univ,Fintype.card_fin]; simpa only [card_map,card_univ,Fintype.card_fin] using hfreeLen.symm.le)
    rw [he]
  have hgeo (p : OrderPair m N) := realized_designated_geometry A B₀ σ τ hσ hτ hd hsep hcover p.1 p.2
  have hg' (p : OrderPair m N) := hgeo p
  dsimp only at hg'
  have hnpos := designated_normalized_experiment M T w u hw hu
  dsimp only at hnpos
  have hweights : (∀ p ∈ S, 0 ≤ μ p) ∧ (∑ p ∈ S, μ p) = 1 :=
    ⟨fun p _ => (hnpos.1 p).le,hnpos.2.1⟩
  have hlen : uFree = N-slots := by simpa only [card_map,card_univ,Fintype.card_fin] using hfreeLen
  obtain ⟨hi,ho,hofree⟩ := designated_forest_room hm hN hH hR hON
  have href : 20*slots ≤ a.r*E.g := by omega
  obtain ⟨_,_,hpt,hps⟩ := designated_top_group_room hr₀ hgz href hr ht hs
  have hrep (p : OrderPair m N) : univ.map (rep p) = rp p := realized_repeat_embedding_image label p.2 τ
  have hfree (p : OrderPair m N) : Disjoint (univ.map (σ' p) ∪ univ.map (τ' p)) (rp p) := by
    rw [hτ']
    exact (hg' p).2.2.2.2.1
  have hfit := designated_forest_fits_root t s
  have hforest := actual_designated_forest_branch_mean S μ hweights.1 hweights.2 E hF hshift σ' τ'
    (fun p _ => (hg' p).1)
    (fun p _ => (hg' p).2.1.comp (fun _ _ h => h))
    (fun p _ => by rw [hτ']; exact (hg' p).2.2.1)
    (fun p _ x hx y hy => (hg' p).2.2.2.1 x hx y (hτ' p ▸ hy))
    hp rp (fun p _ => by rw [hτ']; exact (hg' p).2.2.2.2.2.1) hi.le
    (fun p _ => by rw [(hg' p).2.2.2.2.2.2.2,hB₀]; omega) hz hz'
    t s hr hr₀ hrow (fun p _ => by
      rw [(hg' p).2.2.2.2.2.2.1]
      exact designated_root_repair_budget (by omega) hz' hH hr)
    (by omega) (by omega) hL hMW hclip hq hMK hMg (by omega) (by omega) hrg hlarge
    (designatedForestFits t s) hfit.1 hfit.2
    (designated_forest_fits_children t s) htree hstree hdepth hsdepth hgt hgs recipient
    (fun p _ j v hv => by
      have hgeom := designated_forest_node_geometry (rep p) t s E.g j v hv hpt hps
      exact ⟨(hfree p).mono_right ((hrep p) ▸ hgeom.1),hgeom.2⟩)
    (fun p _ => by simpa only [recipient,hrep] using designated_forest_node_root (rep p) t s hpt hps)
    (fun p _ j l r hv => designated_forest_node_split (rep p) t s j l r hv hpt hps)
    leafRows (fun p _ j extra hv => designated_forest_leaf_geometry (rep p) t s E.g j extra hv hpt hps)
    h B hh hhp hsmall hcharge hbranch
  let f (j : ℕ) := ∑ p, μ p*(𝔼 π,
    (designatedClippedCutoff (E' p) (fun _ : Fin 1 => designatedForestSingle (rep p) t s j) π : ℝ))
  let leaf (j extra : ℕ) := ∑ p ∈ S, μ p*(∑ i, 𝔼 π,
    (designatedClippedCutoff (E.withOrders (σ' p) (τ' p)) (fun _ : Fin 1 => leafRows j extra p i) π : ℝ))
  have he (j extra : ℕ) : leaf j extra = ∑ i ∈ Ico j (j+(extra+1)), f i := by
    simp only [f,leaf,sum_Ico_eq_sum_range,Nat.add_sub_cancel_left]
    rw [sum_comm]
    refine sum_congr rfl fun p _ => ?_
    rw [← mul_sum,← Fin.sum_univ_eq_sum_range]
  change (designatedLeafTotal leaf 0 t+designatedLeafTotal leaf t.rows s)/(a.r : ℝ) ≤ _ at hforest
  rw [show leaf = (fun j extra => ∑ i ∈ Ico j (j+(extra+1)), f i) from funext fun j => funext (he j)] at hforest
  rw [designated_leaf_total_interval,designated_leaf_total_interval] at hforest
  have hsplit : Ico 0 a.r = Ico 0 t.rows ∪ Ico t.rows (t.rows+s.rows) := by
    ext j
    simp only [mem_Ico,mem_union,zero_le,true_and]
    omega
  have hdis : Disjoint (Ico 0 t.rows) (Ico t.rows (t.rows+s.rows)) := by
    refine disjoint_left.mpr fun j hj hj' => ?_
    exact (not_lt_of_ge (mem_Ico.mp hj').1) (mem_Ico.mp hj).2
  rw [zero_add,← sum_union hdis,← hsplit,Nat.Ico_zero_eq_range] at hforest
  exact hforest


/-- The realization with its number of free outside labels
written in terms of the slot count. -/
theorem actual_marked_cyclic_forest_mean {a : Parameters} {m N slots z : ℕ}
    (A M : Row m) (hM : M ⊆ A) (label : Fin slots ↪ Fin N) (marks : ℕ)
    (σ : Fin m ↪ Fin a.n) (τ : Fin N ↪ Fin a.n)
    (hσ : StrictMono σ) (hτ : StrictMono τ) (hd : Disjoint (univ.map σ) (univ.map τ))
    (hsep : ∀ x ∈ univ.map σ, ∀ y ∈ univ.map τ, x < y)
    (hcover : univ.map σ ∪ univ.map τ = (univ : Row a.n))
    (E : CompletedOrderData (m-A.card) (N-slots) a.n)
    (hF : Admissible a E.family) (hshift : Shifted E.family)
    (hm : m = a.r*E.K+a.t) (hN : N+a.t+a.u.toNat = a.r*E.g)
    (hH : A.card+z = a.t) (hR : slots+z = a.t+a.u.toNat)
    (hON : 19*(a.r*E.g) ≤ 20*N) (hgz : 20 ≤ E.g)
    (hz : 2 ≤ z) (hz' : z = E.J*a.r/E.q+1) (hrow : E.K+E.g = a.d)
    (t s : MergeShape) (hr : t.rows+s.rows = a.r) (hr₀ : 0 < a.r)
    (ht : 5*t.rows ≤ 3*a.r) (hs : 5*s.rows ≤ 3*a.r)
    (hL : 0 < E.L) (hMW : E.M = 4*E.q*E.L) (hclip : 20*E.L ≤ E.M) (hq : 2 ≤ E.q)
    (hMK : 8*E.M ≤ E.K) (hMg : 8*E.M ≤ E.g) (hrg : 8 ≤ a.r*E.g) (hlarge : 8000 ≤ E.K)
    (htree : CompletedNodesFit E.q a.r t) (hstree : CompletedNodesFit E.q a.r s)
    (hdepth : CompletedDepthFit E.q t) (hsdepth : CompletedDepthFit E.q s)
    (hgt : GroupBranchGrowth E.q t) (hgs : GroupBranchGrowth E.q s)
    (w : Fin m → ℝ) (u : Fin N → ℝ) (hw : ∀ x, 0 < w x) (hu : ∀ x, 0 < u x)
    (h B : ℝ) (hh : 2 < h) (hhp : h < 256/127)
    (hsmall : let C := 2300000/(E.K : ℝ)
      let U := 2+(E.M : ℝ)+E.L
      completedMergerPowerError C U h ≤ 1/100 ∧ completedMergerPowerError C U 2 ≤ 1/10 ∧
        completedMergerMeanError C h*U ≤ 1/100) :
    let T := designatedMarkedSlots label marks
    let μ := markedForestWeight M T w u
    let E' (p : OrderPair m N) := E.withOrders (realizedFreeEmbedding A p.1 σ)
      ((Fin.castLEEmb (by simp : N-slots ≤ N-(univ.map label).card)).trans
        (realizedFreeEmbedding (univ.map label) p.2 τ))
    let rep (p : OrderPair m N) := realizedRepeatEmbedding label p.2 τ
    let failure (j : ℕ) (v : MergeShape) := ∑ p, μ p*designatedFailure (E' p)
      (designatedForestNode (rep p) t s j v) v.rows
    let C := 120*(1+(1/260 : ℝ))*(E.M : ℝ)^2
    let base := (1+(1/260 : ℝ))*((E.q : ℝ)+1)*((E.M : ℝ)+E.L)^2
    let charge := 2*C
    let D₀ := (230*(E.M : ℝ)^2/E.K)*((E.q : ℝ)+1)^2
    let D₁ := 2300000*(4*(1+1/(h/2-1)))^2 * 4*(base+2*charge)/(2*(1/260 : ℝ)*E.K)
    (∀ j v, designatedForestFits t s j v → CompletedNodesFit E.q a.r v →
      C*(v.rows : ℝ)^2*(failure j v)^(2/h : ℝ) ≤ charge*v.rows) →
    (∀ V : MergeShape, (V = t ∨ V = s) → ∀ p : List (ℕ × MergeShape),
      p.map Prod.snd ∈ completedBranches V → (∀ x ∈ p, designatedForestFits t s x.1 x.2) →
      (∑ i ∈ range p.length, failure (p.getD i (0,.leaf 0)).1 (p.getD i (0,.leaf 0)).2) ≤ B) →
    (∑ j ∈ range a.r, ∑ p, μ p*(𝔼 π,
      (designatedClippedCutoff (E' p) (fun _ : Fin 1 => designatedForestSingle (rep p) t s j) π : ℝ)))/(a.r : ℝ) ≤
      (E.J : ℝ)/E.q+
        ((max D₀ D₁)*(E.q : ℝ)^(-83/200 : ℝ)/(1-(5/4 : ℝ)^(-83/200 : ℝ))+2*E.M*B) := by
  exact actual_marked_cyclic_forest_mean_of_size A M hM label marks σ τ hσ hτ hd hsep hcover E
    (by simp) hF hshift hm hN hH hR hON hgz hz hz' hrow t s hr hr₀ ht hs hL hMW hclip hq hMK hMg
    hrg hlarge htree hstree hdepth hsdepth hgt hgs w u hw hu h B hh hhp hsmall

end WindowTree
