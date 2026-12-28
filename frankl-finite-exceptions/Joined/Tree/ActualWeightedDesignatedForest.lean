module

public import Joined.Tree.DesignatedWeightedRoot
public import Joined.Tree.IndexedDesignatedVarying

@[expose] public section

open Finset Window WindowMerge
open scoped BigOperators

namespace WindowTree

set_option maxHeartbeats 1100000 in
/-- The two completed designated subtrees can be capped separately.
The actual opposite-order root then bounds their leaf means with the
larger branch charge, using each realized free split and repeat set. -/
theorem actual_weighted_designated_forest_mean {Ω : Type*} {a : Parameters} {m N z₀ : ℕ}
    (S : Finset Ω) (w : Ω → ℝ) (hw : ∀ u ∈ S, 0 ≤ w u) (hn : ∑ u ∈ S, w u = 1)
    (A : CompletedOrderData m N a.n) (hD : Admissible a A.family) (hshift : Shifted A.family)
    (σ : Ω → Fin m ↪ Fin a.n) (τ : Ω → Fin N ↪ Fin a.n)
    (hσ : ∀ u ∈ S, StrictMono (σ u)) (hτ : ∀ u ∈ S, StrictMono (τ u))
    (hd : ∀ u ∈ S, Disjoint (univ.map (σ u)) (univ.map (τ u)))
    (hsep : ∀ u ∈ S, ∀ x ∈ univ.map (σ u), ∀ y ∈ univ.map (τ u), x < y)
    (holes repeats : Ω → Row a.n)
    (hcover : ∀ u ∈ S, (univ : Row a.n) \ holes u ⊆ (univ.map (σ u) ∪ univ.map (τ u)) ∪ repeats u)
    (hwidth : m ≤ a.r*A.K+z₀) (hg : ∀ u ∈ S, N+z₀+2*(repeats u).card ≤ a.r*A.g)
    (hz₀ : 2 ≤ z₀) (hthreshold : z₀ = A.J*a.r/A.q + 1)
    (t s : MergeShape) (i : ℕ)
    (hr : t.rows+s.rows = a.r) (hr₀ : 0 < a.r) (hrow : A.K+A.g = a.d)
    (hbudget : ∀ u ∈ S, (holes u).card+A.J*t.rows/A.q+A.J*s.rows/A.q < a.t)
    (hr₁ : t.rows ≤ 4*s.rows) (hr₂ : s.rows ≤ 4*t.rows)
    (hL : 0 < A.L) (hclip : 20*A.L ≤ A.M) (hq : 0 < A.q)
    (hMK : 8*A.M ≤ A.K) (hMg : 8*A.M ≤ A.g)
    (hI : a.r*A.K ≤ m) (hO : 4*(a.r*A.g) ≤ 5*N) (hrg : 8 ≤ a.r*A.g)
    (hlarge : 8000 ≤ A.K)
    (fits : ℕ → MergeShape → Prop) (ht : fits i t) (hs : fits (i+t.rows) s)
    (hchildren : ∀ j l r, fits j (.split l r) → fits j l ∧ fits (j+l.rows) r)
    (htree : CompletedNodesFit A.q a.r t) (hstree : CompletedNodesFit A.q a.r s)
    (hdepth : CompletedDepthFit A.q t) (hsdepth : CompletedDepthFit A.q s)
    (recip : Ω → ℕ → MergeShape → Row a.n)
    (hrecip : ∀ u ∈ S, ∀ j v, fits j v → Disjoint (univ.map (σ u) ∪ univ.map (τ u)) (recip u j v) ∧
      4*(recip u j v).card ≤ v.rows*A.g)
    (hrepeats : ∀ u ∈ S, recip u i t = repeats u ∧ recip u (i+t.rows) s = repeats u)
    (hsplit : ∀ u ∈ S, ∀ j l r, fits j (.split l r) →
      Disjoint (recip u j l) (recip u (j+l.rows) r) ∧
        recip u j (.split l r) = recip u j l ∪ recip u (j+l.rows) r)
    (leaf : ℕ → ℕ → ℝ) (cost : ℕ → MergeShape → ℝ) (B : ℝ)
    (hbranch₁ : designatedBranchCharge cost i t ≤ B)
    (hbranch₂ : designatedBranchCharge cost (i+t.rows) s ≤ B)
    (h base charge : ℝ) (hh : 2 < h) (hhp : h < 256/127) (hb : 0 ≤ base) (hc : 0 ≤ charge)
    (hsmall : let C := 2300000/(A.K : ℝ)
      let U := 2+(A.M : ℝ)+A.L
      completedMergerPowerError C U h ≤ 1/100 ∧ completedMergerPowerError C U 2 ≤ 1/10 ∧
        completedMergerMeanError C h*U ≤ 1/100)
    (hleaf : ∀ j extra, fits j (.leaf extra) → CompletedNodesFit A.q a.r (.leaf extra) →
      CompletedDepthFit A.q (.leaf extra) → ∃ cap : Ω → AdjacentRankCap,
      leaf j extra ≤ (∑ u ∈ S, w u*designatedSignedMean (A.withOrders (σ u) (τ u)) (recip u j (.leaf extra)) (extra+1) (cap u))+
        cost j (.leaf extra)*(.leaf extra : MergeShape).rows ∧
      (∑ u ∈ S, w u*designatedRisk (A.withOrders (σ u) (τ u)) (recip u j (.leaf extra)) (extra+1) (cap u) (1/260) h) ≤
        base*(extra+1 : ℕ))
    (hcharge : ∀ j v, fits j v → CompletedNodesFit A.q a.r v →
      let p := ∑ u ∈ S, w u*designatedFailure (A.withOrders (σ u) (τ u)) (recip u j v) v.rows
      120*(1+(1/260 : ℝ))*(v.rows : ℝ)^2*(A.M : ℝ)^2*p^(2/h : ℝ) ≤ charge*v.rows)
    (hcost : ∀ j l s, fits j (.split l s) → CompletedNodesFit A.q a.r (.split l s) →
      let b := ((l.rows+s.rows : ℕ) : ℝ)
      let D := 2300000/(b*A.K)
      let L := ((base+2*charge)*(3/2 : ℝ)^l.height-2*charge)*l.rows
      let R := ((base+2*charge)*(3/2 : ℝ)^s.height-2*charge)*s.rows
      (completedMergerMeanError D h/(2*(1/260 : ℝ)))*(L+R) +
        (2*b*A.M)*(∑ u ∈ S, w u*designatedFailure (A.withOrders (σ u) (τ u)) (recip u j (.split l s)) (l.rows+s.rows)) ≤ cost j (.split l s)*b) :
    (designatedLeafTotal leaf i t+designatedLeafTotal leaf (i+t.rows) s)/(a.r : ℝ) ≤
      (A.J : ℝ)/A.q+B := by
  have build (j : ℕ) (v : MergeShape) (hv : fits j v) (htree : CompletedNodesFit A.q a.r v)
      (hdepth : CompletedDepthFit A.q v) :=
    indexed_designated_varying_subtree S w hw hn A σ τ hshift hσ hτ hd hsep hL hclip hq hMK hMg hI hO
      hrg hlarge v j fits hv hchildren htree hdepth recip hrecip hsplit leaf cost h base charge hh hhp hb hc
      hsmall hleaf hcharge hcost
  obtain ⟨L,hL',_⟩ := build i t ht htree hdepth
  obtain ⟨R,hR',_⟩ := build (i+t.rows) s hs hstree hsdepth
  have hleft₀ := (indexed_designated_node_bound cost t i).trans
    (mul_le_mul_of_nonneg_right hbranch₁ (Nat.cast_nonneg t.rows))
  have hright₀ := (indexed_designated_node_bound cost s (i+t.rows)).trans
    (mul_le_mul_of_nonneg_right hbranch₂ (Nat.cast_nonneg s.rows))
  have hleft : (∑ u ∈ S, w u*designatedSignedMean (A.withOrders (σ u) (τ u)) (recip u i t) t.rows (L u)) =
      ∑ u ∈ S, w u*designatedSignedMean (A.withOrders (σ u) (τ u)) (repeats u) t.rows (L u) :=
    sum_congr rfl fun u hu => by rw [(hrepeats u hu).1]
  have hright : (∑ u ∈ S, w u*designatedSignedMean (A.withOrders (σ u) (τ u)) (recip u (i+t.rows) s) s.rows (R u)) =
      ∑ u ∈ S, w u*designatedSignedMean (A.withOrders (σ u) (τ u)) (repeats u) s.rows (R u) :=
    sum_congr rfl fun u hu => by rw [(hrepeats u hu).2]
  rw [hleft] at hL'
  rw [hright] at hR'
  have hsize (v : MergeShape) (hv : CompletedNodesFit A.q a.r v) : 5*v.rows ≤ 3*a.r := by
    cases v with
    | leaf extra => exact hv.2
    | split l r => exact hv.2.1
  have hroot := weighted_designated_opposite_root S w hw hn A hD hshift σ τ hd hsep holes repeats
    (fun u hu => (hrepeats u hu).1 ▸ (hrecip u hu i t ht).1) hcover hwidth hg hz₀ hr hrow hbudget
    (hsize t htree) (hsize s hstree) (fun u hu => (hrepeats u hu).1 ▸ (hrecip u hu i t ht).2)
    (fun u hu => (hrepeats u hu).2 ▸ (hrecip u hu (i+t.rows) s hs).2)
    hr₁ hr₂ (by omega) hMK hMg hI hO hrg L R
  dsimp only at hroot
  have hrows : (t.rows : ℝ)+s.rows = a.r := by exact_mod_cast hr
  have hbnd : (z₀ : ℝ)-1 ≤ (A.J : ℝ)/A.q*a.r := by
    rw [hthreshold,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (by exact_mod_cast hq : (0 : ℝ) < A.q)).mpr
    exact_mod_cast Nat.div_mul_le_self (A.J*a.r) A.q
  apply (div_le_iff₀ (Nat.cast_pos.mpr hr₀)).mpr
  nlinarith only [hleft₀,hright₀,hL',hR',hroot,hbnd,congrArg (B*·) hrows]

end WindowTree
