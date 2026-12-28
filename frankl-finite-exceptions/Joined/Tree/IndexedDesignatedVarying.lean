module

public import Joined.Tree.DesignatedAveragedVarying
public import Joined.Tree.GroupSubtrees
public import Joined.Tree.GroupedDepth
public import Joined.Tree.IndexedDesignatedTree

@[expose] public section

open Finset Window WindowMerge
open scoped BigOperators

namespace WindowTree

set_option maxHeartbeats 1000000 in
/-- Construct the actual capped designated subtree above completed
leaves. Local laws are averaged over the designation experiment before
the mean and moment bounds are propagated along the indexed tree. -/
theorem indexed_designated_varying_subtree {Ω : Type*} {m N n r : ℕ}
    (S : Finset Ω) (w : Ω → ℝ) (hw : ∀ u ∈ S, 0 ≤ w u) (hn : ∑ u ∈ S, w u = 1)
    (A : CompletedOrderData m N n) (σ : Ω → Fin m ↪ Fin n) (τ : Ω → Fin N ↪ Fin n)
    (hD : Shifted A.family) (hσ : ∀ u ∈ S, StrictMono (σ u)) (hτ : ∀ u ∈ S, StrictMono (τ u))
    (hd : ∀ u ∈ S, Disjoint (univ.map (σ u)) (univ.map (τ u)))
    (hsep : ∀ u ∈ S, ∀ x ∈ univ.map (σ u), ∀ y ∈ univ.map (τ u), x < y)
    (hL : 0 < A.L) (hclip : 20*A.L ≤ A.M) (hq : 0 < A.q)
    (hMK : 8*A.M ≤ A.K) (hMg : 8*A.M ≤ A.g) (hI : r*A.K ≤ m) (hO : 4*(r*A.g) ≤ 5*N)
    (hrg : 8 ≤ r*A.g) (hlarge : 8000 ≤ A.K)
    (t : MergeShape) (i : ℕ) (fits : ℕ → MergeShape → Prop) (ht : fits i t)
    (hchildren : ∀ j l r, fits j (.split l r) → fits j l ∧ fits (j+l.rows) r)
    (htree : CompletedNodesFit A.q r t) (hdepth : CompletedDepthFit A.q t)
    (recip : Ω → ℕ → MergeShape → Row n)
    (hrecip : ∀ u ∈ S, ∀ j v, fits j v → Disjoint (univ.map (σ u) ∪ univ.map (τ u)) (recip u j v) ∧
      4*(recip u j v).card ≤ v.rows*A.g)
    (hsplit : ∀ u ∈ S, ∀ j l r, fits j (.split l r) →
      Disjoint (recip u j l) (recip u (j+l.rows) r) ∧
        recip u j (.split l r) = recip u j l ∪ recip u (j+l.rows) r)
    (leaf : ℕ → ℕ → ℝ) (cost : ℕ → MergeShape → ℝ)
    (h base charge : ℝ) (hh : 2 < h) (hhp : h < 256/127) (hb : 0 ≤ base) (hc : 0 ≤ charge)
    (hsmall : let C := 2300000/(A.K : ℝ)
      let U := 2+(A.M : ℝ)+A.L
      completedMergerPowerError C U h ≤ 1/100 ∧ completedMergerPowerError C U 2 ≤ 1/10 ∧
        completedMergerMeanError C h*U ≤ 1/100)
    (hleaf : ∀ j extra, fits j (.leaf extra) → CompletedNodesFit A.q r (.leaf extra) →
      CompletedDepthFit A.q (.leaf extra) → ∃ cap : Ω → AdjacentRankCap,
      leaf j extra ≤ (∑ u ∈ S, w u*designatedSignedMean (A.withOrders (σ u) (τ u)) (recip u j (.leaf extra)) (extra+1) (cap u))+
        cost j (.leaf extra)*(.leaf extra : MergeShape).rows ∧
      (∑ u ∈ S, w u*designatedRisk (A.withOrders (σ u) (τ u)) (recip u j (.leaf extra)) (extra+1) (cap u) (1/260) h) ≤ base*(extra+1 : ℕ))
    (hcharge : ∀ j v, fits j v → CompletedNodesFit A.q r v →
      let p := ∑ u ∈ S, w u*designatedFailure (A.withOrders (σ u) (τ u)) (recip u j v) v.rows
      120*(1+(1/260 : ℝ))*(v.rows : ℝ)^2*(A.M : ℝ)^2*p^(2/h : ℝ) ≤ charge*v.rows)
    (hcost : ∀ j l s, fits j (.split l s) → CompletedNodesFit A.q r (.split l s) →
      let b := ((l.rows+s.rows : ℕ) : ℝ)
      let D := 2300000/(b*A.K)
      let L := ((base+2*charge)*(3/2 : ℝ)^l.height-2*charge)*l.rows
      let R := ((base+2*charge)*(3/2 : ℝ)^s.height-2*charge)*s.rows
      (completedMergerMeanError D h/(2*(1/260 : ℝ)))*(L+R) +
        (2*b*A.M)*(∑ u ∈ S, w u*designatedFailure (A.withOrders (σ u) (τ u)) (recip u j (.split l s)) (l.rows+s.rows)) ≤ cost j (.split l s)*b) :
    ∃ cap : Ω → AdjacentRankCap,
      designatedLeafTotal leaf i t ≤ (∑ u ∈ S, w u*designatedSignedMean (A.withOrders (σ u) (τ u)) (recip u i t) t.rows (cap u)) +
        designatedNodeCharge cost i t ∧
      (∑ u ∈ S, w u*designatedRisk (A.withOrders (σ u) (τ u)) (recip u i t) t.rows (cap u) (1/260) h) ≤
        ((base+2*charge)*(3/2 : ℝ)^t.height-2*charge)*t.rows := by
  let ok j v := fits j v ∧ CompletedNodesFit A.q r v ∧ CompletedDepthFit A.q v
  let mean j v (cap : Ω → AdjacentRankCap) := ∑ u ∈ S, w u*designatedSignedMean (A.withOrders (σ u) (τ u)) (recip u j v) v.rows (cap u)
  let risk j v (cap : Ω → AdjacentRankCap) := ∑ u ∈ S, w u*designatedRisk (A.withOrders (σ u) (τ u)) (recip u j v) v.rows (cap u) (1/260) h
  refine (indexed_designated_cap_construction t i ok ⟨ht,htree,hdepth⟩
    (fun j l s hp => ⟨⟨(hchildren j l s hp.1).1,hp.2.1.2.2.2.2.1,hp.2.2.2.1⟩,
      ⟨(hchildren j l s hp.1).2,hp.2.1.2.2.2.2.2,hp.2.2.2.2⟩⟩)
    (fun _ _ (_ : Ω → AdjacentRankCap) => True) mean risk leaf cost base charge hb hc ?leaf ?step).imp ?result
  case result => exact fun cap hcap => hcap.2
  case leaf =>
    intro j extra hp
    obtain ⟨cap,hm,hR⟩ := hleaf j extra hp.1 hp.2.1 hp.2.2
    exact ⟨cap,trivial,hm,hR⟩
  case step =>
    intro j l s cap₁ cap₂ hp _ _ hLcost hRcost
    let a := l.rows
    let b := s.rows
    let C := 2300000/(((a+b : ℕ) : ℝ)*A.K)
    let U := (((a+b : ℕ) : ℝ))*(2+(A.M : ℝ)+A.L)
    have ha : 0 < a := by cases l <;> have := hp.2.1.2.2.2.2.1.1 <;> omega
    have hb' : 0 < b := by cases s <;> have := hp.2.1.2.2.2.2.2.1 <;> omega
    have hlarge' : 8000 ≤ (a+b)*A.K := by
      have hh := Nat.mul_le_mul_right A.K (show 1 ≤ a+b by omega)
      exact hlarge.trans (by simpa only [one_mul] using hh)
    have hK : (0 : ℝ) < A.K := by exact_mod_cast (show 0 < A.K by omega)
    have hpos : (0 : ℝ) < ((a+b : ℕ) : ℝ) := by positivity
    have hmul : C*U = (2300000/(A.K : ℝ))*(2+(A.M : ℝ)+A.L) := by
      dsimp only [C,U]
      field_simp
    have hpow (t : ℝ) : completedMergerPowerError C U t =
        completedMergerPowerError (2300000/(A.K : ℝ)) (2+(A.M : ℝ)+A.L) t := by
      unfold completedMergerPowerError
      simp only [Nat.cast_ofNat]
      calc
        _ = 24*(C*U)*((2*3^(t-1))*(2/(1-(t-1)*(127/129)))^(129/256 : ℝ)) := by ring
        _ = _ := by rw [hmul]; ring
    have hmean : completedMergerMeanError C h*U =
        completedMergerMeanError (2300000/(A.K : ℝ)) h*(2+(A.M : ℝ)+A.L) := by
      unfold completedMergerMeanError
      calc
        _ = (C*U)*(4*(1+1/(h/2-1)))^2 := by ring
        _ = _ := by rw [hmul]; ring
    have hsmall' : completedMergerPowerError C U h ≤ 1/100 ∧ completedMergerPowerError C U 2 ≤ 1/10 ∧
        completedMergerMeanError C h*U ≤ 1/100 := by rw [hpow,hpow,hmean]; exact hsmall
    obtain ⟨hl,hs⟩ := hchildren j l s hp.1
    obtain ⟨cap,hm,hR⟩ := designated_averaged_varying_orders S w hw hn A σ τ hD hσ hτ hd hsep
      (fun u => recip u j l) (fun u => recip u (j+l.rows) s) (fun u hu => (hsplit u hu j l s hp.1).1)
      (fun u hu => by rw [← (hsplit u hu j l s hp.1).2]; exact (hrecip u hu _ _ hp.1).1)
      ha hb' hL hclip hp.2.1.2.2.1 hp.2.1.2.2.2.1 hp.2.1.2.1 hMK hMg hI hO hrg
      (fun u hu => (hrecip u hu j l hl).2) (fun u hu => (hrecip u hu (j+l.rows) s hs).2) hlarge'
      h hh hhp cap₁ cap₂ hsmall'
    have hpool : ∀ u ∈ S, recip u j l∪recip u (j+l.rows) s = recip u j (.split l s) :=
      fun u hu => (hsplit u hu j l s hp.1).2.symm
    have hterms : (∑ u ∈ S, w u*(designatedRisk (A.withOrders (σ u) (τ u)) (recip u j l) a (cap₁ u) (1/260) h+
        designatedRisk (A.withOrders (σ u) (τ u)) (recip u (j+l.rows) s) b (cap₂ u) (1/260) h)) = risk j l cap₁+risk (j+l.rows) s cap₂ := by
      simp only [risk,a,b,mul_add,sum_add_distrib]
    dsimp only at hm hR
    have hmeanPool :
        (∑ u ∈ S, w u*designatedSignedMean (A.withOrders (σ u) (τ u)) (recip u j l∪recip u (j+l.rows) s) (a+b) (cap u)) =
        mean j (.split l s) cap :=
      sum_congr rfl fun u hu => by rw [hpool u hu]; rfl
    have hriskPool :
        (∑ u ∈ S, w u*designatedRisk (A.withOrders (σ u) (τ u)) (recip u j l∪recip u (j+l.rows) s) (a+b) (cap u) (1/260) h) =
        risk j (.split l s) cap :=
      sum_congr rfl fun u hu => by rw [hpool u hu]; rfl
    have hfailure :
        (∑ u ∈ S, w u*designatedFailure (A.withOrders (σ u) (τ u)) (recip u j l∪recip u (j+l.rows) s) (a+b)) =
        ∑ u ∈ S, w u*designatedFailure (A.withOrders (σ u) (τ u)) (recip u j (.split l s)) (a+b) :=
      sum_congr rfl fun u hu => by rw [hpool u hu]
    rw [hmeanPool,hterms,hfailure] at hm
    rw [hriskPool,hfailure] at hR
    change risk j (.split l s) cap ≤ (3/2)*(risk j l cap₁+risk (j+l.rows) s cap₂) + _ at hR
    refine ⟨cap,trivial,?_,?_⟩
    · have hC : 0 ≤ completedMergerMeanError C h/(2*(1/260 : ℝ)) := by
        dsimp only [completedMergerMeanError,C]
        positivity
      change mean j l cap₁+mean (j+l.rows) s cap₂ ≤ _
      have hLhs : mean j l cap₁+mean (j+l.rows) s cap₂ =
          ∑ u ∈ S, w u*(designatedSignedMean (A.withOrders (σ u) (τ u)) (recip u j l) a (cap₁ u)+
            designatedSignedMean (A.withOrders (σ u) (τ u)) (recip u (j+l.rows) s) b (cap₂ u)) := by
        simp only [mean,a,b,mul_add,sum_add_distrib]
      rw [hLhs]
      refine hm.trans ?_
      rw [add_assoc]
      exact add_le_add le_rfl ((add_le_add (mul_le_mul_of_nonneg_left (add_le_add hLcost hRcost) hC) le_rfl).trans
        (by simpa only [C,a,b,MergeShape.rows,Nat.cast_add] using hcost j l s hp.1 hp.2.1))
    · exact hR.trans (add_le_add le_rfl (hcharge j (.split l s) hp.1 hp.2.1))

end WindowTree
