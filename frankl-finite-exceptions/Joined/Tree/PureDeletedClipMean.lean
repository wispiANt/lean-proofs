module

public import Joined.Tree.EmbeddedClippedLeafMean

@[expose] public section

open Finset Window WindowRanks
open scoped BigOperators

namespace WindowTree

attribute [local instance] Classical.propDecidable

set_option maxHeartbeats 800000 in
/-- The gain in the clipped mean from deleting initial inside labels
is the sum of nonnegative gains at the active ranks. In particular,
the change of any one active rank is bounded by the mean gain. -/
theorem pure_deleted_clip_mean {a : Parameters} (v : Split a) (hm : v.m ≤ a.n)
    (F : Family a.n) (hF : Admissible a F) (hshift : Shifted F)
    (hK : v.K ≤ a.d) (d L M J q : ℕ) (hd : d ≤ v.m)
    (hMK : M ≤ v.K) (hLg : L ≤ v.g) (hI : v.K+L ≤ v.m-d) (hO : v.g+M ≤ v.N) :
    let A₀ := clippedOrderData v hm F L M J q
    ∃ A : CompletedOrderData (v.m-d) v.N a.n,
      A.family = F ∧ A.K = v.K ∧ A.g = v.g ∧ A.L = L ∧ A.M = M ∧ A.J = J ∧ A.q = q ∧
      StrictMono A.inside ∧ StrictMono A.outside ∧
      Disjoint (univ.map A.inside) (univ.map A.outside) ∧
      (∀ x ∈ univ.map A.inside, ∀ y ∈ univ.map A.outside, x < y) ∧
      univ \ ((univ.map A.inside) ∪ (univ.map A.outside)) = initialSegment a.n d ∧
      univ.map A.inside = (univ.map A₀.inside) \ initialSegment a.n d ∧
      A.outside = A₀.outside ∧
      (∀ l : ℕ, l ≤ v.K → v.K-l ≤ v.m-d → v.g+l ≤ v.N →
        density (productSlice (v.m-d) v.N (v.K-l) (v.g+l))
          (· ∉ acceptedProductSlice A.inside A.outside F (v.K-l) (v.g+l)) ≤ v.reject F l) ∧
      let Δ (z : ℤ) :=
        let k := ((v.K : ℤ)+z).toNat
        let l := ((v.g : ℤ)-z).toNat
        density (productSlice v.m v.N k l) (· ∉ acceptedProductSlice A₀.inside A₀.outside F k l) -
          density (productSlice (v.m-d) v.N k l) (· ∉ acceptedProductSlice A.inside A.outside F k l)
      let μ := (𝔼 π, (A.clippedCutoff 1 π : ℝ)) - (𝔼 π, (A₀.clippedCutoff 1 π : ℝ))
      0 ≤ μ ∧ μ = ∑ z ∈ Ioc (-(M : ℤ)) (L : ℤ), Δ z ∧
        ∀ z ∈ Ioc (-(M : ℤ)) (L : ℤ), 0 ≤ Δ z ∧ Δ z ≤ μ := by
  intro A₀
  obtain ⟨A,hAF,hAK,hAg,hAL,hAM,hAJ,hAq,hσ,hτ,hdis,hsep,hcover,hAo,hsplit,hDdis,hmin,hbad⟩ :=
    deleted_pure_order_geometry v hm F hF hshift d hd L M J q
  have hinside : univ.map A.inside = (univ.map A₀.inside) \ initialSegment a.n d := by
    change univ.map A.inside = univ.map (rankPairInside v hm) \ initialSegment a.n d
    rw [hsplit,union_sdiff_cancel_right hDdis.symm]
  refine ⟨A,hAF,hAK,hAg,hAL,hAM,hAJ,hAq,hσ,hτ,hdis,hsep,hcover,
    hinside,hAo,fun l hl hi ho => hbad l hl hK hi ho,?_⟩
  intro Δ μ
  obtain ⟨_,_,_,_,hd₀,hs₀,_⟩ := pure_tree_label_parts v hm
  have hd₀' : Disjoint (univ.map A₀.inside) (univ.map A₀.outside) := hd₀
  have hs₀' : ∀ x ∈ univ.map A₀.inside, ∀ y ∈ univ.map A₀.outside, x < y := hs₀
  have hrow : v.K+v.g = a.d := by unfold Split.g; omega
  have hsize (X : Row a.n) (hX : X ∈ F) : X.card = v.K+v.g := (hF.1 X hX).trans hrow.symm
  have hsizeA (X : Row a.n) (hX : X ∈ A.family) : X.card = A.K+A.g := by
    rw [hAF] at hX
    simpa only [hAK,hAg] using hsize X hX
  have hwin (z : ℤ) (hz : z ∈ Icc (-(M : ℤ)) (L : ℤ)) :
      0 ≤ (v.K : ℤ)+z ∧ (v.K : ℤ)+z ≤ ↑(v.m-d) ∧
        0 ≤ (v.g : ℤ)-z ∧ (v.g : ℤ)-z ≤ v.N := by
    obtain ⟨hz₁,hz₂⟩ := mem_Icc.mp hz
    omega
  have hwinA (z : ℤ) (hz : z ∈ Icc (-(A.M : ℤ)) (A.L : ℤ)) :
      0 ≤ (A.K : ℤ)+z ∧ (A.K : ℤ)+z ≤ ↑(v.m-d) ∧ 0 ≤ (A.g : ℤ)-z ∧ (A.g : ℤ)-z ≤ v.N := by
    simpa only [hAK,hAg] using hwin z (by simpa only [hAM,hAL] using hz)
  have hwin₀ (z : ℤ) (hz : z ∈ Icc (-(M : ℤ)) (L : ℤ)) :
      0 ≤ (v.K : ℤ)+z ∧ (v.K : ℤ)+z ≤ v.m ∧ 0 ≤ (v.g : ℤ)-z ∧ (v.g : ℤ)-z ≤ v.N := by
    obtain ⟨ha,hb,hc,he⟩ := hwin z hz
    exact ⟨ha,hb.trans (by exact_mod_cast Nat.sub_le v.m d),hc,he⟩
  have hμ₀ := embedded_clipped_leaf_mean A₀ hshift hsize hd₀' hs₀' hMK hLg hwin₀
  have hμ := embedded_clipped_leaf_mean A (by rwa [hAF]) hsizeA hdis hsep
    (by rwa [hAM,hAK]) (by rwa [hAL,hAg]) hwinA
  dsimp only at hμ hμ₀
  simp only [hAM,hAL,hAK,hAg,hAF] at hμ
  have hΔ (z : ℤ) (hz : z ∈ Ioc (-(M : ℤ)) (L : ℤ)) : 0 ≤ Δ z := by
    obtain ⟨ha,hb,hc,he⟩ := hwin z (mem_Icc.mpr ⟨(mem_Ioc.mp hz).1.le,(mem_Ioc.mp hz).2⟩)
    have hk : ((v.K : ℤ)+z).toNat ≤ v.m-d := by omega
    have hl : ((v.g : ℤ)-z).toNat ≤ v.N := by omega
    have ht : ((v.K : ℤ)+z).toNat + ((v.g : ℤ)-z).toNat = v.K+v.g := by omega
    apply sub_nonneg.mpr
    dsimp only [A₀,clippedOrderData]
    rw [hAo]
    exact deleted_order_rejection_le (rankPairInside v hm) A.inside (rankPairOutside v hm)
      (initialSegment a.n d) F hshift (fun X hX => (hsize X hX).trans ht.symm)
      hsplit hDdis hd₀ hmin hk hl
  have heq : μ = ∑ z ∈ Ioc (-(M : ℤ)) (L : ℤ), Δ z := by
    dsimp only [μ,Δ]
    rw [hμ,hμ₀]
    simp only [A₀,clippedOrderData,CompletedOrderData.K,CompletedOrderData.g,
      CompletedOrderData.L,CompletedOrderData.M,CompletedOrderData.family]
    rw [add_sub_add_left_eq_sub,← sum_sub_distrib]
    exact sum_congr rfl fun z _ => by ring
  refine ⟨heq ▸ sum_nonneg hΔ,heq,fun z hz => ⟨hΔ z hz,?_⟩⟩
  rw [heq]
  exact single_le_sum (fun z hz => hΔ z hz) hz

end WindowTree
