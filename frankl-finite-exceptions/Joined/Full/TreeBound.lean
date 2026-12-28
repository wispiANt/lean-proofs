module

public import Joined.Full.NodeBudget

@[expose] public section

/-! 25.3(b): the weighted cyclic tree mean from one likelihood bound at every node, for any
number of marks. Adapted from earlier work on this problem. -/

open Finset Window WindowMerge LastTools WindowTree
open scoped BigOperators Pointwise

namespace WindowFull

set_option maxHeartbeats 1700000 in
/-- The weighted cyclic tree mean. There is no bound on the number of marks here. -/
theorem cyclic_tree_bound (J q : ℕ) (hJ : 8 ≤ J) (hq : 1000 * J < q) :
    ∃ (C c κ κ' δ₀ : ℝ) (k₀ : ℕ), 0 < C ∧ 0 < c ∧ 0 < κ ∧ 0 < κ' ∧ 0 < δ₀ ∧
    ∀ {a : Parameters} {m N slots z : ℕ}
    (A M : Row m) (_ : M ⊆ A) (label : Fin slots ↪ Fin N) (marks : ℕ)
    (σ : Fin m ↪ Fin a.n) (τ : Fin N ↪ Fin a.n)
    (_ : StrictMono σ) (_ : StrictMono τ) (_ : Disjoint (univ.map σ) (univ.map τ))
    (_ : ∀ x ∈ univ.map σ, ∀ y ∈ univ.map τ, x < y)
    (_ : univ.map σ ∪ univ.map τ = (univ : Row a.n))
    (E : CompletedOrderData (m - A.card) (N - (univ.map label).card) a.n)
    (_ : Admissible a E.family) (_ : Shifted E.family)
    (_ : m = a.r * E.K + a.t) (_ : N + a.t + a.u.toNat = a.r * E.g)
    (_ : A.card + z = a.t) (_ : slots + z = a.t + a.u.toNat)
    (_ : 19 * (a.r * E.g) ≤ 20 * N) (_ : 20 ≤ E.g)
    (_ : 2 ≤ z) (_ : z = E.J * a.r / E.q + 1) (_ : E.K + E.g = a.d)
    (t s : MergeShape) (_ : t.rows + s.rows = a.r) (_ : 0 < a.r)
    (_ : 5 * t.rows ≤ 3 * a.r) (_ : 5 * s.rows ≤ 3 * a.r)
    (_ : 0 < E.L) (_ : E.M = 4 * E.q * E.L) (_ : 20 * E.L ≤ E.M) (_ : 2 ≤ E.q)
    (_ : 8 * E.M ≤ E.K) (_ : 8 * E.M ≤ E.g) (_ : 8 ≤ a.r * E.g) (_ : 8000 ≤ E.K)
    (_ : CompletedNodesFit E.q a.r t) (_ : CompletedNodesFit E.q a.r s)
    (_ : CompletedDepthFit E.q t) (_ : CompletedDepthFit E.q s)
    (_ : GroupBranchGrowth E.q t) (_ : GroupBranchGrowth E.q s)
    (_ : E.J = J) (_ : E.q = q)
    (_ : 20 * E.L ≤ E.K) (_ : 20 * E.L ≤ E.g)
    (_ : (E.K - E.L) + (E.K - E.L) ≤ m) (_ : (E.g + E.L) + (E.g + E.L) ≤ N)
    (_ : k₀ ≤ E.K - E.L) (_ : k₀ ≤ E.g + E.L)
    (w : Fin m → ℝ) (u : Fin N → ℝ) (_ : ∀ x, 0 < w x) (_ : ∀ y, 0 < u y)
    (X₀ Y₀ T₀ : ℝ) (_ : 0 ≤ X₀) (_ : 0 ≤ Y₀)
    (_ : NodeDensity M label marks w u t s a.r E.K E.g E.L X₀ Y₀)
    (B₀ : ℕ) (_ : 2 ≤ (κ/2) * B₀) (h : ℝ) (_ : 2 < h) (_ : h < 256/127)
    (_ : let C := 2300000/(E.K : ℝ)
      let U := 2 + (E.M : ℝ) + E.L
      completedMergerPowerError C U h ≤ 1/100 ∧ completedMergerPowerError C U 2 ≤ 1/10 ∧
        completedMergerMeanError C h * U ≤ 1/100),
    let τ₀ := Real.sqrt (X₀ + Y₀)
    let δ := density (productSlice m N (E.K - E.L) (E.g + E.L))
      (· ∉ acceptedProductSlice σ τ E.family (E.K - E.L) (E.g + E.L))
    τ₀ ≤ T₀ → δ ≤ 1 → δ ≤ δ₀ → δ^(κ/2) ≤ 1/2 →
    Real.exp (T₀^2/2) * δ^(κ/4) ≤ 1/4 →
    Real.exp (T₀^2/2) * δ^(κ'/4) ≤ 1/4 →
    (δ^(κ'/4))^(2/h : ℝ) ≤ 1/2 →
    let B := 80 * (δ/(q : ℝ)^(J-1)) + ((C*B₀+18*(B₀ : ℝ)^2)*B₀+2) * δ^(1+min c 1) +
          (τ₀ * Real.sqrt δ) *
            (B₀ * (Real.sqrt ((B₀ : ℝ)*(16+C*B₀+18*(B₀ : ℝ)^2)) * Real.exp (B₀*T₀^2/2)) + 2)
    let μ := markedForestWeight M (designatedMarkedSlots label marks) w u
    let E' (p : OrderPair m N) := E.withOrders (realizedFreeEmbedding A p.1 σ)
        (realizedFreeEmbedding (univ.map label) p.2 τ)
    let rep (p : OrderPair m N) := realizedRepeatEmbedding label p.2 τ
    let C₀ := 120*(1+(1/260 : ℝ))*(E.M : ℝ)^2
    let base := (1+(1/260 : ℝ))*((E.q : ℝ)+1)*((E.M : ℝ)+E.L)^2
    let charge := 2*C₀
    let D₀ := (230*(E.M : ℝ)^2/E.K)*((E.q : ℝ)+1)^2
    let D₁ := 2300000*(4*(1+1/(h/2-1)))^2 * 4*(base+2*charge)/(2*(1/260 : ℝ)*E.K)
    (∑ j ∈ range a.r, ∑ p, μ p*(𝔼 π,
      (designatedClippedCutoff (E' p) (fun _ : Fin 1 => designatedForestSingle (rep p) t s j) π : ℝ)))/(a.r : ℝ) ≤
      (E.J : ℝ)/E.q+
        ((max D₀ D₁)*(E.q : ℝ)^(-83/200 : ℝ)/(1-(5/4 : ℝ)^(-83/200 : ℝ))+2*E.M*B) := by
  obtain ⟨C, c, κ, δ₁, k₁, hC, hc, hκ, hδ₁, hbranch⟩ := branch_budget J q hJ hq
  obtain ⟨κ', δ₂, k₂, hκ', hδ₂, hnode⟩ := node_budget J q hJ hq
  refine ⟨C, c, κ, κ', min δ₁ δ₂, max k₁ k₂, hC, hc, hκ, hκ', lt_min hδ₁ hδ₂, ?_⟩
  intro a m N slots z A M hM label marks σ τ hσ hτ hd hsep hcover E hF hshift hm hN hH hR hON hgz hz hz'
    hrow t s hr hr₀ ht hs hL hMW hclip hq₀ hMK hMg hrg hlarge htree hstree hdepth hsdepth hgt hgs
    hEJ hEq hLI hLO hkm hlN hk hl w u hw hu X₀ Y₀ T₀ hX₀ hY₀ hlik
    B₀ hB₀ h hh hhp hsmall τ₀ δ hτ₀ hδone hδ hδhalf hδbranch hδnode hδpow B μ E' rep C₀ base charge D₀ D₁
  have hτsq : X₀ + Y₀ ≤ T₀^2 := by
    rw [← Real.sq_sqrt (add_nonneg hX₀ hY₀)]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hτ₀ 2
  have hnsmall : Real.exp ((X₀ + Y₀)/2) * δ^(κ'/4) ≤ 1/4 :=
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hτsq
      (by norm_num))) (Real.rpow_nonneg (by unfold δ density; positivity) _)).trans hδnode
  let failure (j : ℕ) (V : MergeShape) :=
    ∑ p, μ p*designatedFailure (E' p) (designatedForestNode (rep p) t s j V) V.rows
  have hn (j : ℕ) (V : MergeShape) (hf : designatedForestFits t s j V)
      (hsize : E.q ≤ V.rows ∧ 5*V.rows ≤ 3*a.r) :
      C₀*(V.rows : ℝ)^2*(failure j V)^(2/h : ℝ) ≤ charge*V.rows ∧ (δ = 0 → failure j V = 0) := by
    obtain ⟨hb, hhi⟩ := hsize
    exact hnode A M hM label marks σ τ hd hσ hτ E hshift hEJ hEq hm hN hH hR hr₀
      hON ((le_max_right k₁ k₂).trans hk) ((le_max_right k₁ k₂).trans hl)
      hgz hkm hlN hLI hLO t s hr ht hs w u hw hu X₀ Y₀ hX₀ hY₀ hlik
      hδone (hδ.trans (min_le_right _ _)) hnsmall j V hf (hEq ▸ hb) hhi h C₀ hh.le
      (by dsimp only [C₀]; positivity) hδpow
  have hb (V : MergeShape) (hV : V = t ∨ V = s) (p : List (ℕ × MergeShape))
      (hp : p.map Prod.snd ∈ completedBranches V) (hpf : ∀ v ∈ p, designatedForestFits t s v.1 v.2) :
      (∑ i ∈ range p.length, failure (p.getD i (0, .leaf 0)).1 (p.getD i (0, .leaf 0)).2) ≤ B := by
    have hf : CompletedNodesFit E.q a.r V := by rcases hV with rfl | rfl; exact htree; exact hstree
    have hgrowth : GroupBranchGrowth E.q V := by rcases hV with rfl | rfl; exact hgt; exact hgs
    have hδnon : 0 ≤ δ := by unfold δ density; positivity
    rcases hδnon.eq_or_lt with he | hpos
    · have hz₀ (i : ℕ) (hi : i ∈ range p.length) :
          failure (p.getD i (0, .leaf 0)).1 (p.getD i (0, .leaf 0)).2 = 0 := by
        have hm : p.getD i (0, .leaf 0) ∈ p := by
          rw [List.getD_eq_getElem _ _ (mem_range.mp hi)]
          exact List.getElem_mem _
        have hnodeSize := completed_branch_node_size E.q a.r V hf _ hp _ (List.mem_map.mpr ⟨_, hm, rfl⟩)
        exact (hn _ _ (hpf _ hm) hnodeSize).2 he.symm
      rw [sum_eq_zero hz₀]
      dsimp only [B]
      positivity
    · exact hbranch A M hM label marks σ τ hd hσ hτ E hshift hEJ hEq hm hN hH hR hr₀
        hON ((le_max_left k₁ k₂).trans hk) ((le_max_left k₁ k₂).trans hl)
        hgz hkm hlN hLI hLO t s hr ht hs w u hw hu X₀ Y₀ T₀ hX₀ hY₀ hlik B₀ hB₀
        hτ₀ hpos hδone (hδ.trans (min_le_left _ _)) hδhalf hδbranch V hV (hEq ▸ hf) (hEq ▸ hgrowth) p hp hpf
  exact actual_marked_cyclic_forest_mean_of_size A M hM label marks σ τ hσ hτ hd hsep hcover E rfl
    hF hshift hm hN hH hR hON hgz hz hz' hrow t s hr hr₀ ht hs hL hMW hclip hq₀ hMK hMg hrg hlarge
    htree hstree hdepth hsdepth hgt hgs w u hw hu h B hh hhp hsmall (fun j V hf ht => (hn j V hf (by
      cases V with
      | leaf _ => exact ht
      | split _ _ => exact ⟨ht.1, ht.2.1⟩)).1) hb

end WindowFull
