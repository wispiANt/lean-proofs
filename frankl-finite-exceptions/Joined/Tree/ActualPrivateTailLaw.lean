module

public import Joined.Tree.PrivateNegativeRankLaw
public import Joined.Tree.SplitCutoffMean

@[expose] public section

open Finset Window WindowRanks
open scoped BigOperators

namespace WindowTree

attribute [local instance] Classical.propDecidable

/-- The ordinary clipped cutoff tested at an active offset is
exactly the original family membership on that realized rank. -/
theorem actual_single_cutoff_survival {a : Parameters} (v : Split a) (hm : v.m ≤ a.n)
    (hK : v.K ≤ a.d) (D : Family a.n) (hD : Admissible a D) (hshift : Shifted D)
    (M L J q : ℕ) (hM : M ≤ v.K) (hg : L ≤ v.g) (hI : v.K+L ≤ v.m) (hO : v.g+M ≤ v.N)
    (p : OrderPair v.m v.N) (z : ℤ) (hz : z ∈ Ioc (-(M : ℤ)) (L : ℤ)) :
    let A := clippedOrderData v hm D L M J q
    z ≤ A.clippedCutoff 1 p ↔ A.pool 1 p z ∈ D := by
  intro A
  let σ := p.1.toEmbedding.trans A.inside
  let τ := p.2.toEmbedding.trans A.outside
  have hσ : univ.map σ = univ.map A.inside := permuted_order_labels _ _
  have hτ : univ.map τ = univ.map A.outside := permuted_order_labels _ _
  have hd : Disjoint (univ.map σ) (univ.map τ) := by
    rw [hσ,hτ]
    have h₁ : univ.map A.inside = initialSegment a.n v.m := map_orderEmbOfFin_univ ..
    have h₂ : univ.map A.outside = (initialSegment a.n v.m)ᶜ := map_orderEmbOfFin_univ ..
    rw [h₁,h₂]
    exact disjoint_compl_right
  have hD' (X : Row a.n) (hX : X ∈ D) : X.card = v.K+v.g := by
    have h := hD.1 X hX
    dsimp only [Split.g]
    omega
  have hsize (z : ℤ) (hz : z ∈ Ioc (-(M : ℤ)) (L : ℤ)) :
      0 ≤ (v.K : ℤ)+z ∧ (v.K : ℤ)+z ≤ v.m ∧ 0 ≤ (v.g : ℤ)-z ∧ (v.g : ℤ)-z ≤ v.N := by
    have h := mem_Ioc.mp hz
    omega
  let P (z : ℤ) := chainPool σ τ v.K v.g z ∈ D
  have he : A.clippedCutoff 1 p = lastPassing (-(M : ℤ)) L P := by
    simp only [A,clippedOrderData,CompletedOrderData.clippedCutoff,CompletedOrderData.lo,
      CompletedOrderData.hi,Nat.cast_one,neg_one_mul,one_mul,CompletedOrderData.pool]
    apply lastPassing_congr_active
    intro z hz
    have hh := hsize z hz
    have h := clipped_single_prefix_above_bottom D hD' σ τ hd hM z hz hh.2.1 hh.2.2.2 hg
    rw [hσ] at h
    exact h
  rw [he]
  simpa only [P,σ,τ,A,clippedOrderData,CompletedOrderData.pool,
    CompletedOrderData.K,CompletedOrderData.g,one_mul] using
      lastPassing_survival P hz (actual_row_cutoff_nesting v hm D hshift M L hsize p)

/-- The actual conditional rejection event has the nested
inside sample and outside extension law at a fixed negative rank. -/
theorem actual_private_cutoff_rejection {a : Parameters} (v : Split a) (hm : v.m ≤ a.n)
    (hK : v.K ≤ a.d) (D : Family a.n) (hD : Admissible a D) (hshift : Shifted D)
    (M L J q j : ℕ) (hM : M ≤ v.K) (hg : L ≤ v.g) (hI : v.K+L ≤ v.m) (hO : v.g+M ≤ v.N)
    (hj : j < M) (U : Row v.m) (V : Row v.N) (hU : U ∈ slice v.m v.K) (hV : V ∈ slice v.N v.g) :
    let A := clippedOrderData v hm D L M J q
    (𝔼 p ∈ privateTrialOrders v.K v.g false U V, if A.clippedCutoff 1 p < -(j : ℤ) then (1 : ℝ) else 0) =
      𝔼 X ∈ U.powersetCard (v.K-j), 𝔼 Y ∈ Vᶜ.powersetCard j,
        if X.map A.inside ∪ (V∪Y).map A.outside ∉ D then (1 : ℝ) else 0 := by
  intro A
  calc
    _ = 𝔼 p ∈ privateTrialOrders v.K v.g false U V, if A.pool 1 p (-(j : ℤ)) ∉ D then (1 : ℝ) else 0 := by
      refine expect_congr rfl fun p _ => ?_
      have h := actual_single_cutoff_survival v hm hK D hD hshift M L J q hM hg hI hO p (-(j : ℤ))
        (mem_Ioc.mpr ⟨by omega,by omega⟩)
      change -(j : ℤ) ≤ A.clippedCutoff 1 p ↔ A.pool 1 p (-(j : ℤ)) ∈ D at h
      exact if_congr (lt_iff_not_ge.trans (not_congr h)) rfl rfl
    _ = _ := actual_private_negative_rank_pool A U V hU hV j (by change j ≤ v.K; omega) (by change v.K ≤ v.m; omega) (by change v.g+j ≤ v.N; omega)
      (fun X => if X ∉ D then 1 else 0)

end WindowTree
