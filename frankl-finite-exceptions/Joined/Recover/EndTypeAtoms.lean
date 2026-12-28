module

public import Joined.Recover.BridgeSliceMarginal
public import Joined.Recover.EndCellSizes
public import Joined.Recover.PartitionCount

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Window.Recover

theorem encodeEndCounts_some {B : ℕ} (z : EndCell B → ℕ)
    (q : EndCell B → Fin (4*B+1)) :
    encodeEndCounts z = some q ↔ (∑ c, z c) ≤ 4*B ∧ ∀ c, z c = (q c).val := by
  unfold encodeEndCounts
  split_ifs with h
  · constructor
    · intro he
      exact ⟨h,fun c => congrArg (fun v : EndCell B → Fin (4*B+1) => (v c).val) (Option.some.inj he)⟩
    · rintro ⟨_,he⟩
      congr 1
      funext c
      exact Fin.ext (he c)
  · simp [h]

theorem end_counts_slice_card (a : Parameters) {B : ℕ} (hB : 0 < B)
    (hFit : 2*(B*a.r) ≤ a.n) (z : EndCell B → ℕ) (hz : (∑ c, z c) ≤ a.d) :
    ((Window.slice a.n a.d).filter fun X => ∀ c, endCounts a.r B X c = z c).card =
      (a.n-2*(B*a.r)).choose (a.d-∑ c, z c) *
        ∏ c : EndCell B, (endCut a.r B (c.2.val+1)-endCut a.r B c.2.val).choose (z c) := by
  classical
  let U := (univ : Finset (EndCell B)).biUnion fun c => (endCell a.r B c : Row a.n)
  let A (c : Option (EndCell B)) : Row a.n := c.elim (univ \ U) (endCell a.r B)
  let q (c : Option (EndCell B)) : ℕ := c.elim (a.d-∑ j, z j) z
  have hDisj : (Set.univ : Set (Option (EndCell B))).PairwiseDisjoint A := by
    intro j _ k _ hjk
    cases j with
    | none =>
      cases k with
      | none => exact (hjk rfl).elim
      | some k =>
        apply disjoint_left.mpr
        intro x hx hk
        exact (mem_sdiff.mp hx).2 (mem_biUnion.mpr ⟨k,mem_univ _,hk⟩)
    | some j =>
      cases k with
      | none =>
        apply disjoint_left.mpr
        intro x hx hk
        exact (mem_sdiff.mp hk).2 (mem_biUnion.mpr ⟨j,mem_univ _,hx⟩)
      | some k =>
        exact endCells_disjoint hB hFit (Set.mem_univ j) (Set.mem_univ k)
          (fun he => hjk (congrArg some he))
  have hCover : (univ : Finset (Option (EndCell B))).biUnion A = univ := by
    ext x
    simp only [mem_biUnion,mem_univ,true_and,iff_true]
    by_cases hx : x ∈ U
    · obtain ⟨c,_,hc⟩ := mem_biUnion.mp hx
      exact ⟨some c,hc⟩
    · exact ⟨none,mem_sdiff.mpr ⟨mem_univ _,hx⟩⟩
  have hP (X : Row a.n) : X.card = (X ∩ A none).card + ∑ c : EndCell B, (X ∩ A (some c)).card := by
    rw [card_eq_sum_partition X A hDisj (hCover.symm ▸ subset_univ X),Fintype.sum_option]
  have hSets : ((Window.slice a.n a.d).filter fun X => ∀ c, endCounts a.r B X c = z c) =
      (univ.powerset).filter fun X => X ⊆ (univ : Finset (Option (EndCell B))).biUnion A ∧
        ∀ c, (X ∩ A c).card = q c := by
    ext X
    simp only [mem_filter,mem_slice,mem_powerset,subset_univ,hCover,true_and]
    constructor
    · rintro ⟨hX,hz'⟩ c
      cases c with
      | none =>
        have h := hP X
        change (∀ c : EndCell B, (X ∩ A (some c)).card = z c) at hz'
        simp only [hz',hX] at h
        change (X ∩ A none).card = a.d-∑ j, z j
        omega
      | some c => exact hz' c
    · intro h
      have hEnd (c : EndCell B) : (X ∩ A (some c)).card = z c := h (some c)
      refine ⟨?_,hEnd⟩
      rw [hP X,h none]
      simp only [hEnd,q,Option.elim_none,Nat.sub_add_cancel hz]
  rw [hSets,partition_count A q hDisj,Fintype.prod_option]
  have hCard : (A none).card = a.n-2*(B*a.r) := by
    change (univ \ U).card = _
    rw [card_sdiff_of_subset (subset_univ U),card_univ,Fintype.card_fin,endCells_card hB hFit]
  rw [hCard]
  simp only [A,q,Option.elim_some,Option.elim_none]
  simp_rw [endCell_card hB (show B*a.r ≤ a.n by omega)]

theorem endTypeLaw_atom (a : Parameters) {B : ℕ} (hB : 0 < B)
    (hFit : 2*(B*a.r) ≤ a.n) (q : EndCell B → Fin (4*B+1))
    (hq : (∑ c, (q c).val) ≤ 4*B) (hd : (∑ c, (q c).val) ≤ a.d) :
    (endTypeLaw a B).real {some q} =
      ((a.n-2*(B*a.r)).choose (a.d-∑ c, (q c).val) : ℝ) *
        (∏ c : EndCell B, ((endCut a.r B (c.2.val+1)-endCut a.r B c.2.val).choose (q c).val : ℝ)) /
        (a.n.choose a.d : ℝ) := by
  let F := (Window.slice a.n a.d).filter fun X => ∀ c, endCounts a.r B X c = (q c).val
  have hSet : (rowEndType a.r B : Row a.n → EndType B) ⁻¹' {some q} =
      {X | ∀ c, endCounts a.r B X c = (q c).val} := by
    ext X
    simp only [Set.mem_preimage,Set.mem_singleton_iff,Set.mem_ofPred_eq,rowEndType,encodeEndCounts_some]
    exact ⟨And.right,fun he => ⟨(by simpa only [he] using hq),he⟩⟩
  unfold endTypeLaw Measure.real
  rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,hSet]
  have hMass : ((sliceMeasure a) {X | ∀ c, endCounts a.r B X c = (q c).val}).toReal =
      sliceFamilyMass a F := by
    unfold sliceFamilyMass sliceMeasure Measure.real
    simp only [Measure.uniformOfFinset_apply,Set.mem_ofPred_eq,ENNReal.toReal_div,ENNReal.toReal_natCast]
    congr 2
    apply congrArg Finset.card
    ext X
    simp only [mem_filter,mem_coe,F]
    tauto
  rw [hMass,slice_measure_card a F (filter_subset _ _)]
  change ((Window.slice a.n a.d).filter fun X => ∀ c, endCounts a.r B X c = (q c).val).card /
    (a.n.choose a.d : ℝ) = _
  rw [end_counts_slice_card a hB hFit (fun c => (q c).val) hd,Nat.cast_mul,Nat.cast_prod]

end Window.Recover
