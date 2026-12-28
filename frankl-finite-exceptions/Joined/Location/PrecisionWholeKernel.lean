module

public import Joined.Location.LocalRankLaw
public import Joined.Location.NaturalRankLaw

@[expose] public section

namespace Window.Location

open Finset LastTools

/-- The auxiliary test on the full row, with impossible deletions set to zero. -/
noncomputable def auxiliaryTest {m' m N' N : ℕ} (f : Test (m+N)) : Test (m'+N') :=
  fun X => if (lastPart X).card ≤ N then
    splitKernel (lastPart X).card f (firstPart X) (lastPart X) else 0

/-- On each feasible rank the auxiliary test has exactly the original
conditional mean. -/
theorem auxiliary_test_rank_mean {m' m N' N k l : ℕ}
    (hm : m' ≤ m) (hN : N ≤ N') (hk : k ≤ m') (hl : l ≤ N)
    (f : Test (m+N)) :
    expectation (naturalRank (m'+N') (k+l) m' k) (auxiliaryTest f) =
      expectation (naturalRank (m+N) (k+l) m k) f := by
  unfold naturalRank
  rw [local_rank_mean,local_rank_mean,← split_kernel_rank_mean hm hN hk hl f]
  apply smean_congr
  intro U _ _
  apply smean_congr
  intro V _ hV
  simp [auxiliaryTest, first_part_join, last_part_join,hV,hl]

/-- The auxiliary test is dominated pointwise by the same capped test
used for the end operations. -/
theorem auxiliary_test_dominated {m' m N' N d : ℕ} (hm : m' ≤ m) (hN : N ≤ N')
    (hd : d ≤ m+N) (f : Test (m+N)) (hf : ShiftedTest (d := d) f)
    (X : Row (m'+N')) (hX : X.card = d) :
    auxiliaryTest f X ≤ f (cappedPlacementRow hd (m-m') X hX) := by
  let U := firstPart X
  let V := lastPart X
  have hJoin : joinParts U V = X := join_split_parts X
  have hD : U.card+V.card = d := by rw [← join_parts_card,hJoin,hX]
  unfold auxiliaryTest
  change (if V.card ≤ N then splitKernel V.card f U V else 0) ≤ _
  split
  · rename_i hV
    subst hD
    have hk : U.card ≤ m' := by simpa using card_le_univ U
    have h := split_kernel_dominated hm hN hk hV U V rfl rfl f hf
    have hCap (Y : Row (m'+N')) (hY : Y.card = U.card+V.card) (he : joinParts U V = Y) :
        cappedPlacementRow hd (m-m') (joinParts U V) (join_parts_card U V) =
          cappedPlacementRow hd (m-m') Y hY := by subst Y; rfl
    exact h.trans_eq (congrArg f (hCap X hX hJoin))
  · apply (hf.1 _ _).1
    apply mem_slice.mpr
    unfold cappedPlacementRow
    rw [card_image_of_injective _ (capped_end_placement_strictMono hd _ _ (X.orderEmbOfFin hX).strictMono).injective,
      card_univ,Fintype.card_fin]

/-- The auxiliary kernel maps a test with nonnegative slice values to
another test with nonnegative slice values. -/
theorem auxiliary_test_nonneg {m' m N' N d : ℕ} (f : Test (m+N))
    (hf : ∀ X ∈ slice (m+N) d, 0 ≤ f X) (X : Row (m'+N')) (hX : X.card = d) :
    0 ≤ auxiliaryTest f X := by
  let U := firstPart X
  let V := lastPart X
  have hJoin : joinParts U V = X := join_split_parts X
  have hD : U.card+V.card = d := by rw [← join_parts_card,hJoin,hX]
  unfold auxiliaryTest
  change 0 ≤ if V.card ≤ N then splitKernel V.card f U V else 0
  split
  · unfold splitKernel insertionTest deletionTest
    apply div_nonneg _ (by positivity)
    apply sum_nonneg
    intro I hI
    apply div_nonneg _ (by positivity)
    apply sum_nonneg
    intro J hJ
    rw [dite_eq_left (mem_slice.mp (mem_filter.mp hJ).1)]
    apply hf
    apply mem_slice.mpr
    rw [join_parts_card,card_map,compression_card _ _ _ rfl (mem_filter.mp hJ).2,hD]
  · exact le_rfl

end Window.Location

namespace Window.Location

open Finset

/-- Any two splits with the same rank offset origin may express their
conditional laws by the same natural count. -/
theorem signed_rank_eq_natural_rank {a : Parameters} (b : Split a) (k : ℕ) :
    b.rank ((k:ℤ)-b.K) = naturalRank a.n a.d b.m k := by
  ext X
  rw [Split.rank,naturalRank,mem_filter,mem_filter]
  simp only [Split.offset,sub_left_inj,Int.natCast_inj]

theorem auxiliary_test_offset_mean {m' m N' N k l K r t r' t' : ℕ}
    (hm : m' ≤ m) (hN : N ≤ N') (hk : k ≤ m') (hl : l ≤ N)
    (f : Test (m+N)) :
    let a : Parameters := ⟨r,t,m+N,k+l⟩
    let a' : Parameters := ⟨r',t',m'+N',k+l⟩
    let b : Split a := ⟨m,K⟩
    let b' : Split a' := ⟨m',K⟩
    rankTestMean b' (auxiliaryTest f) ((k:ℤ)-K) = rankTestMean b f ((k:ℤ)-K) := by
  intro a a' b b'
  change expectation (b'.rank ((k:ℤ)-b'.K)) (auxiliaryTest f) =
    expectation (b.rank ((k:ℤ)-b.K)) f
  rw [signed_rank_eq_natural_rank,signed_rank_eq_natural_rank]
  exact auxiliary_test_rank_mean hm hN hk hl f

end Window.Location
