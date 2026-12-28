module

public import Joined.Tree.ActualDesignatedTopGroups
public import Joined.Tree.ActualMarkedBranchBudget

@[expose] public section

/-! The node and branch budgets of the cyclic tree from one likelihood bound at every node.
Adapted from earlier work on this problem, with one simplification:
the weights and the number of marks enter only through `NodeDensity`. -/

open Finset Window WindowMerge LastTools WindowTree
open scoped BigOperators Pointwise

namespace WindowFull

/-- At every node with at most `3r/5` rows the likelihood of the pool at `-rows L` has
second moment `exp (rows X) - 1` inside and `exp (rows Y) - 1` outside. -/
def NodeDensity {m N slots : ℕ} (M : Row m) (label : Fin slots ↪ Fin N) (marks : ℕ)
    (w : Fin m → ℝ) (u : Fin N → ℝ) (t s : MergeShape) (r K g L : ℕ) (X Y : ℝ) : Prop :=
  ∀ (j : ℕ) (v : MergeShape), designatedForestFits t s j v → 5 * v.rows ≤ 3 * r →
    (let Q (S : Row m) := Real.exp (logCellLikelihood univ w M.card 0 S);
      (𝔼 S ∈ slice m (v.rows * (K - L)), (Q S / smean univ (v.rows * (K - L)) Q - 1)^2) ≤
        Real.exp (v.rows * X) - 1) ∧
    (let T := designatedMarkedSlots label marks
      let i := (T ∩ designatedForestNode label t s j v).card
      let Q (S : Row N) := Real.exp (logCellLikelihood univ u (T.card - i) i S);
      (𝔼 S ∈ slice N (v.rows * (g + L)), (Q S / smean univ (v.rows * (g + L)) Q - 1)^2) ≤
        Real.exp (v.rows * Y) - 1)

private theorem index_le_size (q : ℕ) (hq : 4 ≤ q) (i b : ℕ)
    (h : (q : ℝ) * (5/4 : ℝ)^i ≤ b) : i ≤ b := by
  have hi := one_add_mul_le_pow (show (-2 : ℝ) ≤ (1/4 : ℝ) by norm_num) i
  rw [show (1 : ℝ) + 1/4 = 5/4 by norm_num] at hi
  have hq' : (4 : ℝ) ≤ q := by exact_mod_cast hq
  have hj := mul_le_mul_of_nonneg_left hi (show (0 : ℝ) ≤ q by positivity)
  have hprod := mul_le_mul_of_nonneg_right hq' (show (0 : ℝ) ≤ i by positivity)
  exact_mod_cast (show (i : ℝ) ≤ b by nlinarith only [h, hj, hprod, hq'])

set_option maxHeartbeats 1200000 in
/-- The sum of the tilted failures along a branch. -/
theorem branch_budget (J q : ℕ) (hJ : 8 ≤ J) (hq : 1000 * J < q) :
    ∃ (C c κ δ₀ : ℝ) (k₀ : ℕ), 0 < C ∧ 0 < c ∧ 0 < κ ∧ 0 < δ₀ ∧
      ∀ {m N n slots r tDef uDef z : ℕ} (A M : Row m) (_ : M ⊆ A)
      (label : Fin slots ↪ Fin N) (marks : ℕ) (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n)
      (_ : Disjoint (univ.map σ) (univ.map τ)) (_ : StrictMono σ) (_ : StrictMono τ)
      (E : CompletedOrderData (m - A.card) (N - (univ.map label).card) n)
      (_ : Shifted E.family) (_ : E.J = J) (_ : E.q = q)
      (_ : m = r * E.K + tDef) (_ : N + tDef + uDef = r * E.g)
      (_ : A.card + z = tDef) (_ : slots + z = tDef + uDef) (_ : 0 < r)
      (_ : 19 * (r * E.g) ≤ 20 * N)
      (_ : k₀ ≤ E.K - E.L) (_ : k₀ ≤ E.g + E.L) (_ : 20 ≤ E.g)
      (_ : (E.K - E.L) + (E.K - E.L) ≤ m) (_ : (E.g + E.L) + (E.g + E.L) ≤ N)
      (_ : 20 * E.L ≤ E.K) (_ : 20 * E.L ≤ E.g)
      (t s : MergeShape) (_ : t.rows + s.rows = r)
      (_ : 5 * t.rows ≤ 3 * r) (_ : 5 * s.rows ≤ 3 * r)
      (w : Fin m → ℝ) (u : Fin N → ℝ) (_ : ∀ x, 0 < w x) (_ : ∀ y, 0 < u y)
      (X₀ Y₀ T₀ : ℝ) (_ : 0 ≤ X₀) (_ : 0 ≤ Y₀)
      (_ : NodeDensity M label marks w u t s r E.K E.g E.L X₀ Y₀)
      (B₀ : ℕ) (_ : 2 ≤ (κ/2) * B₀),
      let τ₀ := Real.sqrt (X₀ + Y₀)
      let δ := density (productSlice m N (E.K - E.L) (E.g + E.L))
        (· ∉ acceptedProductSlice σ τ E.family (E.K - E.L) (E.g + E.L))
      τ₀ ≤ T₀ → 0 < δ → δ ≤ 1 → δ ≤ δ₀ → δ^(κ/2) ≤ 1/2 →
      Real.exp (T₀^2/2) * δ^(κ/4) ≤ 1/4 →
      let μ := markedForestWeight M (designatedMarkedSlots label marks) w u
      let E' (p : OrderPair m N) := E.withOrders (realizedFreeEmbedding A p.1 σ)
        (realizedFreeEmbedding (univ.map label) p.2 τ)
      let p (j : ℕ) (v : MergeShape) := ∑ π, μ π * designatedFailure (E' π)
        (designatedForestNode (realizedRepeatEmbedding label π.2 τ) t s j v) v.rows
      ∀ (V : MergeShape), (V = t ∨ V = s) → CompletedNodesFit q r V → GroupBranchGrowth q V →
        ∀ path : List (ℕ × MergeShape), path.map Prod.snd ∈ completedBranches V →
        (∀ x ∈ path, designatedForestFits t s x.1 x.2) →
        (∑ i ∈ range path.length, p (path.getD i (0, .leaf 0)).1 (path.getD i (0, .leaf 0)).2) ≤
          80 * (δ/(q : ℝ)^(J-1)) + ((C*B₀+18*(B₀ : ℝ)^2)*B₀+2) * δ^(1+min c 1) +
          (τ₀ * Real.sqrt δ) *
            (B₀ * (Real.sqrt ((B₀ : ℝ)*(16+C*B₀+18*(B₀ : ℝ)^2)) * Real.exp (B₀*T₀^2/2)) + 2) := by
  obtain ⟨C, c, κ, δ₀, k₀, hC, hc, hκ, hδ₀, hbound⟩ := actual_designated_branch_failure_bound J q hJ hq
  refine ⟨C, c, κ, δ₀, k₀, hC, hc, hκ, hδ₀, ?_⟩
  intro m N n slots r tDef uDef z A M hM label marks σ τ hd hσ hτ E hshift hEJ hEq hm hN hA hR hr
    hroomO hk hl hg hkm hlN hLI hLO t s hrts ht hs w u hw hu X₀ Y₀ T₀ hX₀ hY₀ hlik B₀ hB₀
    τ₀ δ hτ₀ hδ hδ₁ hδ₀' hδhalf hDsmall μ E' p V hV hfit hgrow path hp hpfit
  let B := univ.map label
  let T := designatedMarkedSlots label marks
  let j (i : ℕ) := (path.getD i (0, .leaf 0)).1
  let v (i : ℕ) := (path.getD i (0, .leaf 0)).2
  let f (i : ℕ) := (v i).rows
  let R (i : ℕ) := designatedForestNode label t s (j i) (v i)
  have hKM : E.L ≤ E.K := by omega
  have hT : T ⊆ B := map_subset_map.mpr (filter_subset _ _)
  have hP (i : ℕ) (hi : i ∈ range path.length) : path.getD i (0, .leaf 0) ∈ path := by
    rw [List.getD_eq_getElem _ _ (mem_range.mp hi)]
    exact List.getElem_mem _
  have hPath (i : ℕ) (_ : i ∈ range path.length) : (path.map Prod.snd).getD i (.leaf 0) = v i :=
    List.getD_map path (0, .leaf 0) Prod.snd
  have hgeom (i : ℕ) (hi : i ∈ range path.length) : (q : ℝ) * (5/4)^i ≤ f i := by
    have hh := grouped_branch_geometric q V hgrow (path.map Prod.snd) hp i
      (by simpa only [List.length_map] using mem_range.mp hi)
    rwa [hPath i hi] at hh
  have hsize (i : ℕ) (hi : i ∈ range path.length) : q ≤ f i ∧ 5 * f i ≤ 3 * r :=
    completed_branch_node_size q r V hfit _ hp _
      (List.mem_map.mpr ⟨path.getD i (0, .leaf 0), hP i hi, rfl⟩)
  have hrooms (i : ℕ) (hi : i ∈ range path.length) := actual_designated_slot_room A M hM label marks
    t s (v i) (j i) (hpfit _ (hP i hi)) hm hN hA hR hroomO hrts hr hg ht hs (hsize i hi).2 E.L hLO
  have hbound' := hbound A M B T σ τ hd hσ hτ E hshift hEJ hEq hKM hk hl hkm hlN hM hT
    f R hgeom (fun i hi => index_le_size q (by omega) i (f i) (hgeom i hi))
    (fun i hi => (hrooms i hi).2.2) w u hw hu hδ hδ₁ hδ₀' hδhalf hB₀ 1 τ₀ T₀ zero_le_one
    (Real.sqrt_nonneg _) hτ₀ (by simpa only [one_mul] using hDsmall)
    (fun i => f i * X₀) (fun i => f i * Y₀) (fun i _ => by
      dsimp only [τ₀]
      rw [Real.sq_sqrt (add_nonneg hX₀ hY₀)]
      exact le_of_eq (by ring))
    (fun i hi => (hlik _ _ (hpfit _ (hP i hi)) (hsize i hi).2).1)
    (fun i hi => (hlik _ _ (hpfit _ (hP i hi)) (hsize i hi).2).2)
  simp only [one_mul] at hbound'
  refine le_trans (le_of_eq (sum_congr rfl fun i _ => ?_)) hbound'
  simpa only [p, μ, E', v, j, R, f, B, T, markedForestWeight, designated_forest_node_realized] using
    (designated_normalized_experiment M T w u hw hu).2.2
      (fun π => designatedFailure (E' π) ((π.2 • R i).map τ) (f i))

set_option maxHeartbeats 1300000 in
/-- The moment charge of a completed node, zero rejection density included. -/
theorem node_budget (J q : ℕ) (hJ : 8 ≤ J) (hq : 1000 * J < q) :
    ∃ (κ δ₀ : ℝ) (k₀ : ℕ), 0 < κ ∧ 0 < δ₀ ∧
      ∀ {m N n slots r tDef uDef z : ℕ} (A M : Row m) (_ : M ⊆ A)
      (label : Fin slots ↪ Fin N) (marks : ℕ) (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n)
      (_ : Disjoint (univ.map σ) (univ.map τ)) (_ : StrictMono σ) (_ : StrictMono τ)
      (E : CompletedOrderData (m - A.card) (N - (univ.map label).card) n)
      (_ : Shifted E.family) (_ : E.J = J) (_ : E.q = q)
      (_ : m = r * E.K + tDef) (_ : N + tDef + uDef = r * E.g)
      (_ : A.card + z = tDef) (_ : slots + z = tDef + uDef) (_ : 0 < r)
      (_ : 19 * (r * E.g) ≤ 20 * N)
      (_ : k₀ ≤ E.K - E.L) (_ : k₀ ≤ E.g + E.L) (_ : 20 ≤ E.g)
      (_ : (E.K - E.L) + (E.K - E.L) ≤ m) (_ : (E.g + E.L) + (E.g + E.L) ≤ N)
      (_ : 20 * E.L ≤ E.K) (_ : 20 * E.L ≤ E.g)
      (t s : MergeShape) (_ : t.rows + s.rows = r)
      (_ : 5 * t.rows ≤ 3 * r) (_ : 5 * s.rows ≤ 3 * r)
      (w : Fin m → ℝ) (u : Fin N → ℝ) (_ : ∀ x, 0 < w x) (_ : ∀ y, 0 < u y)
      (X₀ Y₀ : ℝ) (_ : 0 ≤ X₀) (_ : 0 ≤ Y₀)
      (_ : NodeDensity M label marks w u t s r E.K E.g E.L X₀ Y₀),
      let δ := density (productSlice m N (E.K - E.L) (E.g + E.L))
        (· ∉ acceptedProductSlice σ τ E.family (E.K - E.L) (E.g + E.L))
      δ ≤ 1 → δ ≤ δ₀ → Real.exp ((X₀ + Y₀)/2) * δ^(κ/4) ≤ 1/4 →
      let μ := markedForestWeight M (designatedMarkedSlots label marks) w u
      let E' (p : OrderPair m N) := E.withOrders (realizedFreeEmbedding A p.1 σ)
        (realizedFreeEmbedding (univ.map label) p.2 τ)
      ∀ (j : ℕ) (V : MergeShape) (_ : designatedForestFits t s j V)
      (_ : q ≤ V.rows) (_ : 5 * V.rows ≤ 3 * r)
      (h C : ℝ) (_ : 2 ≤ h) (_ : 0 ≤ C) (_ : (δ^(κ/4))^(2/h : ℝ) ≤ 1/2),
      let p := ∑ π, μ π * designatedFailure (E' π)
        (designatedForestNode (realizedRepeatEmbedding label π.2 τ) t s j V) V.rows
      (C * (V.rows : ℝ)^2 * p^(2/h : ℝ) ≤ 2 * C * V.rows) ∧ (δ = 0 → p = 0) := by
  obtain ⟨κ, δ₀, k₁, hκ, hδ₀, hexp⟩ := actual_designated_failure_exponential J q hJ hq
  obtain ⟨k₂, hzero⟩ := actual_designated_failure_zero J q hJ hq
  refine ⟨κ, δ₀, max k₁ k₂, hκ, hδ₀, ?_⟩
  intro m N n slots r tDef uDef z A M hM label marks σ τ hd hσ hτ E hshift hEJ hEq hm hN hA hR hr
    hroomO hk hl hg hkm hlN hLI hLO t s hrts ht hs w u hw hu X₀ Y₀ hX₀ hY₀ hlik
    δ hδ₁ hδ₀' hδsmall μ E' j V hfit hlo hhi h C hh hC hsmall p
  let B := univ.map label
  let T := designatedMarkedSlots label marks
  let R := designatedForestNode label t s j V
  let X := (V.rows : ℝ) * X₀
  let Y := (V.rows : ℝ) * Y₀
  let U := (X₀ + Y₀)/2
  have hU : 0 ≤ U := by dsimp only [U]; positivity
  have hXY : X + Y ≤ 2 * U * V.rows := by
    dsimp only [X, Y, U]
    exact le_of_eq (by ring)
  have hrooms := actual_designated_slot_room A M hM label marks t s V j hfit hm hN hA hR hroomO hrts hr
    hg ht hs hhi E.L hLO
  obtain ⟨hM', hT, hR', hRsize, hi, ho⟩ := hrooms
  have hnode := hlik j V hfit hhi
  let labels (π : OrderPair m N) := ((π.2 • R).map τ)
  have hp : p = ∑ π, markedForestWeight M T w u π * designatedFailure (E' π) (labels π) V.rows := by
    dsimp only [p, μ, labels, T, R]
    simp only [designated_forest_node_realized]
  have hδ : 0 ≤ δ := by unfold δ density; positivity
  rcases hδ.eq_or_lt with hδzero | hδpos
  · have hz := hzero A M B T R σ τ hd hσ hτ E hshift hEJ hEq V.rows hlo (by omega)
      ((le_max_right k₁ k₂).trans hk) ((le_max_right k₁ k₂).trans hl) hkm hlN hM' hT hR' hRsize hi ho
      w u hw hu X Y hnode.1 hnode.2 hδzero.symm
    have hnorm := (designated_normalized_experiment M T w u hw hu).2.2
      (fun π => designatedFailure (E' π) (labels π) V.rows)
    have hnon : 0 ≤ p := by
      rw [hp]
      refine sum_nonneg fun π _ => mul_nonneg ((designated_normalized_experiment M T w u hw hu).1 π).le ?_
      unfold designatedFailure
      exact expect_nonneg fun _ _ => by split <;> norm_num
    have hle : p ≤ 0 := by
      rw [hp]
      exact hnorm.trans_le hz
    have hp₀ := le_antisymm hle hnon
    refine ⟨?_, fun _ => hp₀⟩
    rw [hp₀, Real.zero_rpow (by positivity : (2/h : ℝ) ≠ 0), mul_zero]
    positivity
  · have hbound := hexp A M B T R σ τ hd hσ hτ E hshift hEJ hEq V.rows hlo (by omega)
      ((le_max_left k₁ k₂).trans hk) ((le_max_left k₁ k₂).trans hl) hkm hlN hM' hT hR' hRsize hi ho
      w u hw hu X Y U hU hXY hnode.1 hnode.2 hδpos hδ₁ hδ₀' hδsmall
    refine ⟨?_, fun h => (hδpos.ne' h).elim⟩
    rw [hp]
    exact actual_marked_failure_moment_budget M T E' labels w u hw hu V.rows δ κ h C hδpos hh hC hsmall hbound

end WindowFull
