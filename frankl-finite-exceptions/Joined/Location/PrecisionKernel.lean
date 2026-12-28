module

public import Joined.Location.EmbeddingTransfer
public import Joined.Location.EndAdmissibility
public import Joined.Location.PrecisionPlacement
public import Joined.Window.Ranks

@[expose] public section

namespace Window.Location

open Finset LastTools

/-- Concatenate the two local rows, preserving order within each part. -/
def joinParts {m N : ℕ} (X : Row m) (Y : Row N) : Row (m+N) :=
  X.map (Fin.castAddOrderEmb N).toEmbedding ∪ Y.map (Fin.natAddOrderEmb m).toEmbedding

theorem join_parts_card {m N : ℕ} (X : Row m) (Y : Row N) :
    (joinParts X Y).card = X.card+Y.card := by
  unfold joinParts
  rw [card_union_of_disjoint,card_map,card_map]
  refine disjoint_left.mpr ?_
  intro z hz hy
  obtain ⟨u,_,hu⟩ := mem_map.mp hz
  obtain ⟨v,_,hv⟩ := mem_map.mp hy
  have he := congrArg Fin.val (hu.trans hv.symm)
  change u.val = m+v.val at he
  have := u.isLt
  omega

theorem join_parts_prefix {m N : ℕ} (X : Row m) (Y : Row N) :
    prefixCount m (joinParts X Y) = X.card := by
  unfold prefixCount joinParts
  rw [union_inter_distrib_right,inter_eq_left.mpr,show
      Y.map (Fin.natAddOrderEmb m).toEmbedding ∩ initialSegment (m+N) m = ∅ from ?_,
    union_empty,card_map]
  · simp only [eq_empty_iff_forall_notMem,mem_inter,mem_map,mem_initialSegment]
    rintro z ⟨⟨v,_,rfl⟩,hz⟩
    change m+v.val < m at hz
    omega
  · intro z hz
    obtain ⟨u,_,rfl⟩ := mem_map.mp hz
    exact mem_initialSegment.mpr u.isLt


theorem join_parts_order_image {m N k l : ℕ} (X : Row m) (Y : Row N)
    (hX : X.card = k) (hY : Y.card = l) :
    univ.image (splitOrder (X.orderEmbOfFin hX) (Y.orderEmbOfFin hY)) = joinParts X Y := by
  classical
  let U := X.orderEmbOfFin hX
  let V := Y.orderEmbOfFin hY
  unfold joinParts
  ext z
  constructor
  · intro hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · exact mem_union_left _ (mem_map.mpr ⟨U j,orderEmbOfFin_mem _ _ _,
        by simp [splitOrder,U]⟩)
    · exact mem_union_right _ (mem_map.mpr ⟨V j,orderEmbOfFin_mem _ _ _,
        by simp [splitOrder,V]⟩)
  · intro hz
    rcases mem_union.mp hz with hz | hz
    · obtain ⟨x,hx,rfl⟩ := mem_map.mp hz
      have h : x ∈ univ.image U := by rwa [image_orderEmbOfFin_univ]
      obtain ⟨j,_,rfl⟩ := mem_image.mp h
      exact mem_image.mpr ⟨j.castAdd l,mem_univ _,by simp [splitOrder,U]⟩
    · obtain ⟨y,hy,rfl⟩ := mem_map.mp hz
      have h : y ∈ univ.image V := by rwa [image_orderEmbOfFin_univ]
      obtain ⟨j,_,rfl⟩ := mem_image.mp h
      exact mem_image.mpr ⟨j.natAdd k,mem_univ _,by simp [splitOrder,V]⟩


theorem join_parts_image {m N k l : ℕ} (u : Fin k → Fin m) (v : Fin l → Fin N) :
    univ.image (splitOrder u v) = joinParts (univ.image u) (univ.image v) := by
  classical
  unfold joinParts
  ext z
  constructor
  · intro hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · exact mem_union_left _ (mem_map.mpr ⟨u j,mem_image.mpr ⟨j,mem_univ _,rfl⟩,
        by simp [splitOrder]⟩)
    · exact mem_union_right _ (mem_map.mpr ⟨v j,mem_image.mpr ⟨j,mem_univ _,rfl⟩,
        by simp [splitOrder]⟩)
  · intro hz
    rcases mem_union.mp hz with hz | hz
    · obtain ⟨x,hx,rfl⟩ := mem_map.mp hz
      obtain ⟨j,_,rfl⟩ := mem_image.mp hx
      exact mem_image.mpr ⟨j.castAdd l,mem_univ _,by simp [splitOrder]⟩
    · obtain ⟨y,hy,rfl⟩ := mem_map.mp hz
      obtain ⟨j,_,rfl⟩ := mem_image.mp hy
      exact mem_image.mpr ⟨j.natAdd k,mem_univ _,by simp [splitOrder]⟩

/-- Apply independent uniform zero insertion inside and uniform zero
deletion outside the cut. The second part uses a rank-conditioned kernel. -/
noncomputable def splitKernel {m' m N' N : ℕ} (l : ℕ)
    (f : Test (m+N)) (X : Row m') (Y : Row N') : ℝ :=
  insertionTest (fun U => deletionTest l (fun V => f (joinParts U V)) Y) X

/-- The auxiliary rank mean is the original rank mean. Each direction
uses its uniform marginal separately, so no joint independence
assumption about the unconditioned ranks is needed. -/
theorem split_kernel_rank_mean {m' m N' N k l : ℕ} (hm : m' ≤ m) (hN : N ≤ N')
    (hk : k ≤ m') (hl : l ≤ N) (f : Test (m+N)) :
    smean (univ : Row m') k (fun X =>
      smean (univ : Row N') l (fun Y => splitKernel l f X Y)) =
    smean (univ : Row m) k (fun X => smean (univ : Row N) l (fun Y => f (joinParts X Y))) := by
  have hE (p q : ℕ) (g : Test p) : expectation (slice p q) g = smean (univ : Row p) q g := by
    rw [smean_eq]
    simp only [expectation,slice,card_powersetCard]
  let F (X : Row m') (Y : Row N') := splitKernel l f X Y
  have hComm :
      smean (univ : Row m') k (fun X => smean (univ : Row N') l (F X)) =
      smean (univ : Row N') l (fun Y => smean (univ : Row m') k (fun X => F X Y)) := by
    simp_rw [smean_eq,← sum_div,div_div]
    rw [sum_comm,mul_comm]
  change smean (univ : Row m') k (fun X => smean (univ : Row N') l (F X)) = _
  rw [hComm]
  have hInside (Y : Row N') :
      smean (univ : Row m') k (fun X => F X Y) =
        smean (univ : Row m) k (fun U => deletionTest l (fun V => f (joinParts U V)) Y) := by
    dsimp [F,splitKernel]
    rw [← hE,← hE]
    exact insertion_test_mean hk hm _
  simp_rw [hInside]
  have hComm' :
      smean (univ : Row N') l (fun Y =>
        smean (univ : Row m) k (fun U => deletionTest l (fun V => f (joinParts U V)) Y)) =
      smean (univ : Row m) k (fun U =>
        smean (univ : Row N') l (fun Y => deletionTest l (fun V => f (joinParts U V)) Y)) := by
    simp_rw [smean_eq,← sum_div,div_div]
    rw [sum_comm,mul_comm]
  rw [hComm']
  apply smean_congr
  intro U _ _
  rw [← hE,← hE]
  exact deletion_test_mean hl hN _

/-- Every realization of the two-part kernel is below the capped test;
averaging retains that order. -/
theorem split_kernel_dominated {m' m N' N k l : ℕ} (hm : m' ≤ m) (hN : N ≤ N')
    (hk : k ≤ m') (hl : l ≤ N)
    (X : Row m') (Y : Row N') (hX : X.card = k) (hY : Y.card = l)
    (f : Test (m+N)) (hf : ShiftedTest (d := k+l) f) :
    let hD : k+l ≤ m+N := Nat.add_le_add (hk.trans hm) hl
    splitKernel l f X Y ≤ f (cappedPlacementRow hD (m-m') (joinParts X Y)
      (by rw [join_parts_card,hX,hY])) := by
  intro hD
  let G := f (cappedPlacementRow hD (m-m') (joinParts X Y) (by rw [join_parts_card,hX,hY]))
  let A := (slice m m').attach
  let B := (slice N' N).filter fun I => Y ⊆ I
  have hA : (A.card:ℝ) = m.choose m' := by
    dsimp [A]
    rw [card_attach,slice,card_powersetCard,card_univ,Fintype.card_fin]
  have hB : (B.card:ℝ) = (N'-l).choose (N-l) := by
    unfold B slice
    rw [card_filter_powersetCard_subset _ _ _ (subset_univ Y) (hY ▸ hl),
      card_univ,Fintype.card_fin,hY]
  have hpoint (I : ↥(slice m m')) (J : Row N') (hJ : J ∈ B) :
      f (joinParts (X.map (I.val.orderEmbOfFin (mem_slice.mp I.property)).toEmbedding)
        (compression J (mem_slice.mp (mem_filter.mp hJ).1) Y)) ≤ G := by
    have hJI := (mem_filter.mp hJ).2
    let R := I.val.orderEmbOfFin (mem_slice.mp I.property)
    have hj := mem_slice.mp (mem_filter.mp hJ).1
    let S := J.orderEmbOfFin hj
    let U := compression J hj Y
    let x := X.orderEmbOfFin hX
    let y := U.orderEmbOfFin (compression_card J Y hj hY hJI)
    have h := split_placement_dominated hm hN hD R S x y x.strictMono y.strictMono f hf
    have hU : univ.image (fun i => S (y i)) = Y := by
      rw [← map_compression J hj Y hJI]
      change _ = U.map S.toEmbedding
      rw [← image_orderEmbOfFin_univ U (compression_card J Y hj hY hJI)]
      rw [map_eq_image,image_image]
      rfl
    have hV : univ.image (fun i => R (x i)) = X.map R.toEmbedding := by
      rw [← image_orderEmbOfFin_univ X hX,map_eq_image,image_image]
      rfl
    have hMap : univ.image (splitOrder x (fun i => S (y i))) = joinParts X Y := by
      rw [join_parts_image,image_orderEmbOfFin_univ X hX,hU]
    have hO : splitOrder x (fun i => S (y i)) =
        (joinParts X Y).orderEmbOfFin (by rw [join_parts_card,hX,hY]) := by
      apply orderEmbOfFin_unique _ _
        (split_order_strict x _ x.strictMono (S.strictMono.comp y.strictMono))
      intro i
      rw [← hMap]
      exact mem_image.mpr ⟨i,mem_univ _,rfl⟩
    rw [join_parts_image,hV,image_orderEmbOfFin_univ U (compression_card J Y hj hY hJI),hO] at h
    exact h
  unfold splitKernel insertionTest deletionTest
  change (∑ I ∈ A, (∑ J ∈ B, _) / ((N'-l).choose (N-l):ℝ)) / (m.choose m':ℝ) ≤ G
  apply (div_le_iff₀ (by exact_mod_cast Nat.choose_pos hm)).2
  rw [← hA,mul_comm,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro I _
  apply (div_le_iff₀ (by exact_mod_cast Nat.choose_pos (by omega : N-l ≤ N'-l))).2
  rw [← hB,mul_comm,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro J hj
  rw [dite_eq_left (mem_slice.mp (mem_filter.mp hj).1)]
  exact hpoint I J hj

end Window.Location
