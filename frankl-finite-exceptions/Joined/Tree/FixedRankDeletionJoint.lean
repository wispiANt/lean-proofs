module

public import Joined.Tree.BoundedFirstClip
public import Joined.Tree.ClipDiagonal
public import Joined.Tree.DeletedActualRankLinear

@[expose] public section

open Filter Finset Window WindowRanks LastTools
open scoped BigOperators Topology

namespace WindowTree

attribute [local instance] Classical.propDecidable

/-- The deletion error tends to zero at each fixed rank at the
same short-width threshold as the first clip and private agreement. -/
theorem fixed_rank_deleted_loss_of_first (c₁ δ₀ : ℝ) (hfirst : BoundedFirstClipEstimate c₁ δ₀)
    (s : Sequence) (K : ℕ → ℕ) (hs : TailSetting s K c₁ δ₀)
    (B : ℝ) (hB : 1 ≤ B) (hw : ∀ᶠ i in atTop, ShortWidth s δ₀ K i ≤ B) (j : ℕ) :
    let v i := Split.pure (s.params i) (K i)
    let loss i :=
      let I := initialSegment (s.params i).n (v i).m
      let R := I \ initialSegment (s.params i).n ((s.params i).r/500)
      let O := Iᶜ
      (𝔼 XY ∈ I.powersetCard (K i-j) ×ˢ O.powersetCard ((v i).g+j),
        if XY.1∪XY.2 ∉ s.family i then (1 : ℝ) else 0)-
      (𝔼 XY ∈ R.powersetCard (K i-j) ×ˢ O.powersetCard ((v i).g+j),
        if XY.1∪XY.2 ∉ s.family i then (1 : ℝ) else 0)
    Tendsto loss atTop (𝓝 0) := by
  intro v loss
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨q₀,hq⟩ := hfirst s K hs B hB hw (ε/2) (by positivity)
  let q := max 1 q₀
  obtain ⟨L₀,hL⟩ := hq q (le_max_right _ _)
  let L := max (j+1) L₀
  let M := 4*q*L
  have hjM : j < M := by
    have hb : L ≤ M := by
      dsimp only [M]
      simpa using Nat.mul_le_mul_right L (show 1 ≤ 4*q by have : 1 ≤ q := le_max_left _ _; omega)
    exact (Nat.lt_succ_self j).trans_le ((le_max_left _ _).trans hb)
  filter_upwards [hL L (le_max_right _ _),hs.2.2.1] with i hi hwidth
  have hm : (v i).m ≤ (s.params i).n := hwidth.2.le
  let W := clippedOrderData (v i) hm (s.family i) L M 8 q
  let I := initialSegment (s.params i).n (v i).m
  let R := I \ initialSegment (s.params i).n ((s.params i).r/500)
  let O := Iᶜ
  obtain ⟨W',_,_,_,_,_,_,_,_,ho,ha,_,_,hbound⟩ := (hi hm).2 ((s.params i).r/500) le_rfl
  have hmaps := pure_tree_label_parts (v i) hm
  have hsI : univ.map W.inside = I := hmaps.1
  have hsO : univ.map W.outside = O := hmaps.2.1
  have hsA : univ.map W'.inside = R := by rw [ha,hsI]
  have hsO' : univ.map W'.outside = O := by rw [ho,hsO]
  have hz : -(j : ℤ) ∈ Ioc (-(M : ℤ)) (L : ℤ) := mem_Ioc.mpr ⟨by omega,by omega⟩
  have hk : ((K i : ℤ)+(-(j : ℤ))).toNat = K i-j := by omega
  have hl : ((((v i).g : ℤ)-(-(j : ℤ))).toNat) = (v i).g+j := by omega
  let k := K i-j
  let l := (v i).g+j
  let p := 𝔼 XY ∈ I.powersetCard k ×ˢ O.powersetCard l,
    if XY.1∪XY.2 ∉ s.family i then (1 : ℝ) else 0
  let p' := 𝔼 XY ∈ R.powersetCard k ×ˢ O.powersetCard l,
    if XY.1∪XY.2 ∉ s.family i then (1 : ℝ) else 0
  have hp : p = density (productSlice (v i).m (v i).N k l)
      (· ∉ acceptedProductSlice W.inside W.outside (s.family i) k l) := by
    rw [← embedded_rejection_expectation,hsI,hsO]
  have hp' : p' = density (productSlice ((v i).m-(s.params i).r/500) (v i).N k l)
      (· ∉ acceptedProductSlice W'.inside W'.outside (s.family i) k l) := by
    rw [← embedded_rejection_expectation,hsA,hsO']
  have hr := hbound (-(j : ℤ)) hz
  dsimp only at hr
  rw [hk,hl,← hp,← hp'] at hr
  rw [Real.dist_eq,sub_zero]
  change |p-p'| < ε
  rw [abs_of_nonneg hr.1]
  exact hr.2.trans_lt (by linarith)

end WindowTree
