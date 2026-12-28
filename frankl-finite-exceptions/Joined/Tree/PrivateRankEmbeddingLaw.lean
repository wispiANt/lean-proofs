module

public import Joined.Tree.ActualPrivateTailLaw
public import Joined.Tree.CentralRankLinearBound
public import Joined.Tree.LinearProductMarginals

@[expose] public section

open Finset Window WindowRanks LastTools
open scoped BigOperators

namespace WindowTree

attribute [local instance] Classical.propDecidable

/-- Adding a uniform disjoint set yields the uniform superset
of exactly the prescribed size. -/
theorem uniform_private_superset {α : Type*} [DecidableEq α] (O V : Finset α)
    (hV : V ⊆ O) (j : ℕ) (F : Finset α → ℝ) :
    (𝔼 Y ∈ (O \ V).powersetCard j, F (V∪Y)) =
      𝔼 Y ∈ (O.powersetCard (V.card+j)).filter (V ⊆ ·), F Y := by
  refine expect_nbij (V ∪ ·) ?_ (fun _ _ => rfl) ?_ ?_
  · intro Y hy
    obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hy
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨union_subset hV (hsub.trans sdiff_subset),by
      rw [card_union_of_disjoint (disjoint_sdiff.mono_right hsub),hcard]⟩,subset_union_left⟩
  · intro Y hy Z hz he
    have hY := disjoint_sdiff.mono_right (mem_powersetCard.mp hy).1
    have hZ := disjoint_sdiff.mono_right (mem_powersetCard.mp hz).1
    have h := congrArg (· \ V) he
    simpa only [union_sdiff_cancel_left hY,union_sdiff_cancel_left hZ] using h
  · intro Y hy
    obtain ⟨hy,hsub⟩ := mem_filter.mp hy
    obtain ⟨hyO,hyc⟩ := mem_powersetCard.mp hy
    exact ⟨Y \ V,mem_powersetCard.mpr ⟨sdiff_subset_sdiff_left V hyO,by
      rw [card_sdiff_of_subset hsub,hyc]; omega⟩,union_sdiff_of_subset hsub⟩

/-- Push a uniform subset through the same embedding as its ambient
cell. The entire selected-set law survives relabeling. -/
theorem uniform_private_subset_map {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ↪ β) (A : Finset α) (k : ℕ) (F : Finset β → ℝ) :
    (𝔼 X ∈ A.powersetCard k, F (X.map e)) = 𝔼 X ∈ (A.map e).powersetCard k, F X := by
  rw [powersetCard_map,expect_eq_sum_div_card,expect_eq_sum_div_card,card_map,sum_map]
  rfl

set_option maxHeartbeats 800000 in
/-- The exact ambient conditional negative-rank test on embedded
central labels. -/
theorem actual_private_rejection_embedded {a : Parameters} (v : Split a) (hm : v.m ≤ a.n)
    (hK : v.K ≤ a.d) (D : Family a.n) (hD : Admissible a D) (hshift : Shifted D)
    (M L J q j : ℕ) (hM : M ≤ v.K) (hg : L ≤ v.g) (hI : v.K+L ≤ v.m) (hO : v.g+M ≤ v.N)
    (hj : j < M) (U : Row v.m) (V : Row v.N) (hU : U ∈ slice v.m v.K) (hV : V ∈ slice v.N v.g) :
    let A := clippedOrderData v hm D L M J q
    let O := univ.map A.outside
    (𝔼 p ∈ privateTrialOrders v.K v.g false U V, if A.clippedCutoff 1 p < -(j : ℤ) then (1 : ℝ) else 0) =
      𝔼 X ∈ (U.map A.inside).powersetCard (v.K-j),
        𝔼 Y ∈ (O.powersetCard (v.g+j)).filter ((V.map A.outside) ⊆ ·), if X∪Y ∉ D then (1 : ℝ) else 0 := by
  intro A O
  rw [actual_private_cutoff_rejection v hm hK D hD hshift M L J q j hM hg hI hO hj U V hU hV]
  have he : Vᶜ.map A.outside = O \ V.map A.outside := by
    change ((univ : Row v.N) \ V).map A.outside = _
    exact Finset.map_sdiff _ _
  have hcard : (V.map A.outside).card = v.g := by rw [card_map,(mem_powersetCard.mp hV).2]
  calc
    _ = 𝔼 X ∈ U.powersetCard (v.K-j), 𝔼 Y ∈ (O \ V.map A.outside).powersetCard j,
        if X.map A.inside ∪ (V.map A.outside ∪ Y) ∉ D then (1 : ℝ) else 0 := by
      refine expect_congr rfl fun X _ => ?_
      rw [← he]
      simp only [map_union]
      exact uniform_private_subset_map A.outside Vᶜ j (fun Y => if X.map A.inside ∪ (V.map A.outside ∪ Y) ∉ D then 1 else 0)
    _ = 𝔼 X ∈ (U.map A.inside).powersetCard (v.K-j),
        𝔼 Y ∈ (O \ V.map A.outside).powersetCard j,
          if X ∪ (V.map A.outside ∪ Y) ∉ D then (1 : ℝ) else 0 :=
      uniform_private_subset_map A.inside U (v.K-j) (fun X =>
        𝔼 Y ∈ (O \ V.map A.outside).powersetCard j,
          if X ∪ (V.map A.outside ∪ Y) ∉ D then (1 : ℝ) else 0)
    _ = _ := by
      refine expect_congr rfl fun X _ => ?_
      rw [← hcard]
      exact uniform_private_superset O (V.map A.outside) (map_subset_map.mpr (subset_univ _)) j
        (fun Y => if X ∪ Y ∉ D then 1 else 0)

end WindowTree
