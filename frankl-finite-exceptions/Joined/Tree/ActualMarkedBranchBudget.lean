module

public import Joined.Tree.ActualDesignatedFailureZero

@[expose] public section

open Finset Window WindowMerge LastTools
open scoped BigOperators Pointwise

namespace WindowTree

/-- A scalar budget for the two actual part weights in a marked
experiment. This uses each part's separate normalization. -/
noncomputable def markedForestSizeVariance {m N : ℕ} (r : ℕ)
    (a : Fin m → ℝ) (b : Fin N → ℝ) (σ τ : ℝ) : ℝ :=
  σ^2*(∑ x,(a x)^2)/(r : ℝ)+τ^2*(∑ y,(b y)^2)/(r : ℝ)

private theorem branch_index_le_size (q : ℕ) (hq : 4 ≤ q) (i b : ℕ)
    (h : (q : ℝ)*(5/4 : ℝ)^i ≤ b) : i ≤ b := by
  have hi := one_add_mul_le_pow (show (-2 : ℝ) ≤ (1/4 : ℝ) by norm_num) i
  rw [show (1 : ℝ)+1/4 = 5/4 by norm_num] at hi
  have hq' : (4 : ℝ) ≤ q := by exact_mod_cast hq
  have hj := mul_le_mul_of_nonneg_left hi (show (0 : ℝ) ≤ q by positivity)
  have hprod := mul_le_mul_of_nonneg_right hq' (show (0 : ℝ) ≤ i by positivity)
  exact_mod_cast (show (i : ℝ) ≤ b by nlinarith only [h,hj,hprod,hq'])

set_option maxHeartbeats 1150000 in
/-- Uniformly normalize the finite branch estimate for the actual
cyclically assigned repeat sets. -/
theorem actual_marked_cyclic_branch_budget (J q : ℕ) (hJ : 8 ≤ J) (hq : 1000*J < q) :
    ∃ (C c κ δ₀ : ℝ) (k₀ : ℕ), 0 < C ∧ 0 < c ∧ 0 < κ ∧ 0 < δ₀ ∧
      ∀ {m N n slots r tDef uDef z : ℕ} (A M : Row m) (hM : M ⊆ A)
      (label : Fin slots ↪ Fin N) (marks : ℕ) (hmark : marks ≤ slots) (hmarkr : marks ≤ r)
      (hMr : M.card ≤ r) (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n)
      (hd : Disjoint (univ.map σ) (univ.map τ)) (hσ : StrictMono σ) (hτ : StrictMono τ)
      (E : CompletedOrderData (m-A.card) (N-(univ.map label).card) n)
      (hshift : Shifted E.family) (hEJ : E.J = J) (hEq : E.q = q)
      (hm : m = r*E.K+tDef) (hN : N+tDef+uDef = r*E.g)
      (hA : A.card+z = tDef) (hR : slots+z = tDef+uDef) (hr : 0 < r)
      (hroomI : 19*(r*E.K) ≤ 20*m) (hroomO : 19*(r*E.g) ≤ 20*N)
      (hk : k₀ ≤ E.K-E.L) (hl : k₀ ≤ E.g+E.L) (hK : 96 ≤ E.K) (hg : 96 ≤ E.g)
      (hkm : (E.K-E.L)+(E.K-E.L) ≤ m) (hlN : (E.g+E.L)+(E.g+E.L) ≤ N)
      (hLI : 20*E.L ≤ E.K) (hLO : 20*E.L ≤ E.g)
      (t s : MergeShape) (hrts : t.rows+s.rows = r)
      (ht : 5*t.rows ≤ 3*r) (hs : 5*s.rows ≤ 3*r)
      (a : Fin m → ℝ) (b : Fin N → ℝ) (ha : ∀ x, 0 ≤ a x) (hb : ∀ y, 0 ≤ b y)
      (θ ξ D T₀ : ℝ) (hθ : 0 ≤ θ) (hξ : 0 ≤ ξ) (hD : 0 ≤ D) (hT₀ : 0 ≤ T₀)
      (hIa : ∀ x y, 128*θ*|a x-a y| ≤ D) (hOa : ∀ x y, 128*ξ*|b x-b y| ≤ D)
      (B₀ : ℕ) (hB₀ : 2 ≤ (κ/2)*B₀),
      let G := 64*12*(1+Real.exp D+D)*16^2
      let τ₀ := Real.sqrt (markedForestSizeVariance r a b θ ξ)
      let δ := density (productSlice m N (E.K-E.L) (E.g+E.L))
        (· ∉ acceptedProductSlice σ τ E.family (E.K-E.L) (E.g+E.L))
      τ₀ ≤ T₀ → 0 < δ → δ ≤ 1 → δ ≤ δ₀ → δ^(κ/2) ≤ 1/2 →
      Real.exp (G*T₀^2/2)*δ^(κ/4) ≤ 1/4 →
      let w (x : Fin m) := 1+θ*(E.K : ℝ)*a x
      let u (x : Fin N) := 1+ξ*(E.g : ℝ)*b x
      let μ := markedForestWeight M (designatedMarkedSlots label marks) w u
      let E' (p : OrderPair m N) := E.withOrders (realizedFreeEmbedding A p.1 σ)
        (realizedFreeEmbedding (univ.map label) p.2 τ)
      let p (j : ℕ) (v : MergeShape) := ∑ π, μ π*designatedFailure (E' π)
        (designatedForestNode (realizedRepeatEmbedding label π.2 τ) t s j v) v.rows
      ∀ (V : MergeShape), (V = t ∨ V = s) → CompletedNodesFit q r V → GroupBranchGrowth q V →
        ∀ path : List (ℕ × MergeShape), path.map Prod.snd ∈ completedBranches V →
        (∀ x ∈ path, designatedForestFits t s x.1 x.2) →
        (∑ i ∈ range path.length, p (path.getD i (0,.leaf 0)).1 (path.getD i (0,.leaf 0)).2) ≤
          80*(δ/(q : ℝ)^(J-1))+((C*B₀+18*(B₀ : ℝ)^2)*B₀+2)*δ^(1+min c 1)+
          (τ₀*Real.sqrt (G*δ))*
            (B₀*(Real.sqrt ((B₀ : ℝ)*(16+C*B₀+18*(B₀ : ℝ)^2))*Real.exp (G*B₀*T₀^2/2))+2) := by
  obtain ⟨C,c,κ,δ₀,k₀,hC,hc,hκ,hδ₀,hbound⟩ := actual_designated_branch_failure_bound J q hJ hq
  refine ⟨C,c,κ,δ₀,k₀,hC,hc,hκ,hδ₀,?_⟩
  intro m N n slots r tDef uDef z A M hM label marks hmark hmarkr hMr σ τ hd hσ hτ E hshift hEJ hEq hm hN hA hR hr
    hroomI hroomO hk hl hK hg hkm hlN hLI hLO t s hrts ht hs a b ha hb θ ξ D T₀ hθ hξ hD hT₀ hIa hOa B₀ hB₀
    G τ₀ δ hτ₀ hδ hδ₁ hδ₀' hδhalf hDsmall w u μ E' p V hV hfit hgrow path hp hpfit
  let B := univ.map label
  let T := designatedMarkedSlots label marks
  let j (i : ℕ) := (path.getD i (0,.leaf 0)).1
  let v (i : ℕ) := (path.getD i (0,.leaf 0)).2
  let f (i : ℕ) := (v i).rows
  let R (i : ℕ) := designatedForestNode label t s (j i) (v i)
  let X (i : ℕ) := G*f i*(θ^2*(∑ x,(a x)^2)/(r : ℝ))
  let Y (i : ℕ) := G*f i*(ξ^2*(∑ y,(b y)^2)/(r : ℝ))
  have hKM : E.L ≤ E.K := by omega
  have hGp : 0 ≤ G := by dsimp only [G]; positivity
  have hτpos : 0 ≤ τ₀ := Real.sqrt_nonneg _
  have hw (x : Fin m) : 0 < w x := by
    have hp : 0 ≤ θ*(E.K : ℝ)*a x := mul_nonneg (by positivity) (ha x)
    dsimp only [w]; linarith only [hp]
  have hu (y : Fin N) : 0 < u y := by
    have hp : 0 ≤ ξ*(E.g : ℝ)*b y := mul_nonneg (by positivity) (hb y)
    dsimp only [u]; linarith only [hp]
  have hT : T ⊆ B := map_subset_map.mpr (filter_subset _ _)
  have hP (i : ℕ) (hi : i ∈ range path.length) : path.getD i (0,.leaf 0) ∈ path := by
    rw [List.getD_eq_getElem _ _ (mem_range.mp hi)]
    exact List.getElem_mem _
  have hPath (i : ℕ) (hi : i ∈ range path.length) : (path.map Prod.snd).getD i (.leaf 0) = v i :=
    List.getD_map path (0,.leaf 0) Prod.snd
  have hgeom (i : ℕ) (hi : i ∈ range path.length) : (q : ℝ)*(5/4)^i ≤ f i := by
    have hh := grouped_branch_geometric q V hgrow (path.map Prod.snd) hp i (by simpa only [List.length_map] using mem_range.mp hi)
    rwa [hPath i hi] at hh
  have hsize (i : ℕ) (hi : i ∈ range path.length) : q ≤ f i ∧ 5*f i ≤ 3*r :=
    completed_branch_node_size q r V hfit _ hp _ (List.mem_map.mpr ⟨path.getD i (0,.leaf 0),hP i hi,rfl⟩)
  have hrt : r ≤ 3*t.rows := by omega
  have hrs : r ≤ 3*s.rows := by omega
  have hnode (i : ℕ) (hi : i ∈ range path.length) := actual_marked_node_likelihood
    label marks hmark hmarkr M hMr t s (v i) (j i) (hpfit _ (hP i hi)) hrt hrs
    hr hK hg (hsize i hi).2 hLI hLO hroomI hroomO a b ha hb θ ξ D hθ hξ hD hIa hOa
  have hrooms (i : ℕ) (hi : i ∈ range path.length) := actual_designated_slot_room A M hM label marks
    t s (v i) (j i) (hpfit _ (hP i hi)) hm hN hA hR hroomO hrts hr (by omega) ht hs (hsize i hi).2 E.L hLO
  have hbound' := hbound A M B T σ τ hd hσ hτ E hshift hEJ hEq hKM hk hl hkm hlN hM hT
    f R hgeom (fun i hi => branch_index_le_size q (by omega) i (f i) (hgeom i hi))
    (fun i hi => (hrooms i hi).2.2) w u hw hu hδ hδ₁ hδ₀' hδhalf hB₀ G τ₀ T₀ hGp hτpos hτ₀ hDsmall
    X Y (fun i _ => by
      have hv : 0 ≤ markedForestSizeVariance r a b θ ξ := by unfold markedForestSizeVariance; positivity
      dsimp only [X,Y,τ₀]
      rw [Real.sq_sqrt hv]
      unfold markedForestSizeVariance
      ring_nf
      exact le_rfl)
    (fun i hi => (hnode i hi).1) (fun i hi => (hnode i hi).2)
  refine le_trans (le_of_eq (sum_congr rfl fun i _ => ?_)) hbound'
  simpa only [p,μ,E',v,j,R,f,B,T,markedForestWeight,designated_forest_node_realized] using
    (designated_normalized_experiment M T w u hw hu).2.2
      (fun π => designatedFailure (E' π) ((π.2 • R i).map τ) (f i))

end WindowTree
