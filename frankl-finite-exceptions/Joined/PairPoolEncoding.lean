module

public import Joined.PrescribedTargetKernel
public import Joined.RankPairEncoding
public import Joined.UniformTargetAssembly

@[expose] public section

open Finset Window Last
open scoped BigOperators Pointwise

namespace WindowRanks

private theorem expect_map_embedding {A B : Type*} (e : A ↪ B) (S : Finset A) (F : B → ℝ) :
    (𝔼 x ∈ S.map e, F x) = 𝔼 x ∈ S, F (e x) := by
  unfold Finset.expect
  rw [card_map, sum_map]

noncomputable def rankPairEquiv {a : Parameters} (b : Split a) (hm : b.m ≤ a.n) :
    RowPair b.m b.N ≃ Row a.n :=
  Equiv.ofBijective (rankPairRow b hm)
    ⟨rankPairRow_injective b hm, rankPairRow_surjective b hm⟩

open Classical in
noncomputable def pairArrangements (m n h u v : ℕ) : Finset (Fin h → RowPair m n) :=
  univ.filter fun Q =>
    (∀ i j, i ≠ j → PartDisjoint (Q i) (Q j)) ∧ ∀ i, Q i ∈ productSlice m n u v

private theorem rankPairRow_parts {a : Parameters} (b : Split a) (hm : b.m ≤ a.n)
    (X : RowPair b.m b.N) :
    (rankPairRow b hm X ∩ inside a.n b.m).card = X.1.card ∧
    (rankPairRow b hm X \ inside a.n b.m).card = X.2.card := by
  change (rankPairRow b hm X ∩ initialSegment a.n b.m).card = X.1.card ∧
    (rankPairRow b hm X \ initialSegment a.n b.m).card = X.2.card
  rw [rankPairRow_inside, rankPairRow_outside, card_map, card_map]
  exact ⟨rfl,rfl⟩

private theorem rankPairRow_parts_iff {a : Parameters} (b : Split a) (hm : b.m ≤ a.n)
    (X : RowPair b.m b.N) (k l : ℕ) :
    (rankPairRow b hm X ∩ inside a.n b.m).card = k ∧
    (rankPairRow b hm X \ inside a.n b.m).card = l ↔ X ∈ productSlice b.m b.N k l := by
  rw [(rankPairRow_parts b hm X).1,(rankPairRow_parts b hm X).2]
  simp [productSlice, Window.slice, mem_powersetCard]

private theorem rankPairRow_map_product {a : Parameters} (b : Split a) (hm : b.m ≤ a.n)
    (k l : ℕ) :
    (productSlice b.m b.N k l).map (rankPairEquiv b hm).toEmbedding =
      (univ : Finset (Row a.n)).filter (fun X =>
        (X ∩ inside a.n b.m).card = k ∧ (X \ inside a.n b.m).card = l) := by
  ext X
  let Y := (rankPairEquiv b hm).symm X
  have he : rankPairRow b hm Y = X := (rankPairEquiv b hm).apply_symm_apply X
  simp only [mem_map_equiv,mem_filter,mem_univ,true_and]
  change Y ∈ productSlice b.m b.N k l ↔ _
  rw [← he]
  exact (rankPairRow_parts_iff b hm Y k l).symm

private theorem rankPairRow_map_targetSlice {a : Parameters} (b : Split a) (hm : b.m ≤ a.n)
    (Q : RowPair b.m b.N) (k l : ℕ) :
    ((productSlice b.m b.N k l).filter (fitsPool Q)).map (rankPairEquiv b hm).toEmbedding =
      targetSliceInPool b.m k l (rankPairRow b hm Q) := by
  ext X
  let Y := (rankPairEquiv b hm).symm X
  have he : rankPairRow b hm Y = X := (rankPairEquiv b hm).apply_symm_apply X
  rw [mem_map_equiv, targetSliceInPool, mem_filter, mem_filter, mem_powerset]
  change (Y ∈ productSlice b.m b.N k l ∧ fitsPool Q Y) ↔ _
  rw [← he, rankPairRow_subset_iff, rankPairRow_parts_iff, and_comm]
  rfl

private noncomputable def poolRankEquiv {a : Parameters} (b : Split a) (hm : b.m ≤ a.n) (h : ℕ) :
    (Fin h → RowPair b.m b.N) ≃ (Fin h → Row a.n) :=
  Equiv.piCongrRight fun _ => rankPairEquiv b hm

private theorem rankPairRow_map_arrangement {a : Parameters} (b : Split a) (hm : b.m ≤ a.n)
    (h u v : ℕ) :
    (pairArrangements b.m b.N h u v).map (poolRankEquiv b hm h).toEmbedding =
      disjointPoolArrangements a.n b.m h u v := by
  classical
  ext X
  let Y := (poolRankEquiv b hm h).symm X
  have he : ∀ i, rankPairRow b hm (Y i) = X i := fun i =>
    congrFun ((poolRankEquiv b hm h).apply_symm_apply X) i
  rw [mem_map_equiv]
  change Y ∈ pairArrangements b.m b.N h u v ↔ _
  simp only [pairArrangements, disjointPoolArrangements, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨hd,hs⟩
    refine ⟨?_,?_⟩
    · intro i j hij
      rw [← he i, ← he j, rankPairRow_disjoint_iff]
      exact hd i j hij
    · intro i
      rw [← he i, rankPairRow_parts_iff]
      exact hs i
  · rintro ⟨hd,hs⟩
    exact ⟨fun i j hij => (rankPairRow_disjoint_iff b hm _ _).mp (by rw [he i,he j]; exact hd i j hij),
      fun i => (rankPairRow_parts_iff b hm _ _ _).mp (by rw [he i]; exact hs i)⟩

/-- The one-pool marginals in the two-coordinate encoding are exactly
the product of the two uniform slices used by the prescribed coupling. -/
theorem pair_arrangement_coordinate_uniform {a : Parameters} (b : Split a) (hm : b.m ≤ a.n)
    {h u v : ℕ} {Q : Fin h → RowPair b.m b.N} (hQ : Q ∈ pairArrangements b.m b.N h u v)
    (i : Fin h) (F : RowPair b.m b.N → ℝ) :
    (𝔼 P ∈ pairArrangements b.m b.N h u v, F (P i)) = 𝔼 X ∈ productSlice b.m b.N u v, F X := by
  classical
  let e := rankPairEquiv b hm
  let E := poolRankEquiv b hm h
  have hQ' : E Q ∈ disjointPoolArrangements a.n b.m h u v := by
    rw [← rankPairRow_map_arrangement b hm]
    exact mem_map_of_mem E.toEmbedding hQ
  have H := disjoint_pool_coordinate_uniform hQ' i (fun X => F (e.symm X))
  rw [← rankPairRow_map_arrangement b hm, ← rankPairRow_map_product b hm, expect_map_embedding, expect_map_embedding] at H
  simpa [E, e, poolRankEquiv] using H

private def intervalPool {n h u : ℕ} (hu : h*u ≤ n) (i : Fin h) : Row n :=
  (univ : Finset (Fin u)).map ⟨fun x => ⟨i.val*u+x.val, by
    have h := (Nat.mul_le_mul_right u (show i.val+1 ≤ h by omega)).trans hu
    rw [Nat.add_mul, one_mul] at h
    exact (Nat.add_lt_add_left x.isLt _).trans_le h⟩,
    fun x y h => Fin.ext (Nat.add_left_cancel (congrArg (Fin.val : Fin n → ℕ) h))⟩

private theorem intervalPool_disjoint {n h u : ℕ} (hu : h*u ≤ n)
    (i j : Fin h) (hij : i ≠ j) : Disjoint (intervalPool hu i) (intervalPool hu j) := by
  apply disjoint_left.mpr
  intro x hi hj
  obtain ⟨p,_,hp⟩ := mem_map.mp hi
  obtain ⟨q,_,hq⟩ := mem_map.mp hj
  have hp' : i.val*u+p.val = x.val := congrArg Fin.val hp
  have hq' : j.val*u+q.val = x.val := congrArg Fin.val hq
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hh := Nat.mul_le_mul_right u (show i.val+1 ≤ j.val by exact hlt)
    rw [Nat.add_mul, one_mul] at hh
    have hlt' := p.isLt
    omega
  · have hh := Nat.mul_le_mul_right u (show j.val+1 ≤ i.val by exact hgt)
    rw [Nat.add_mul, one_mul] at hh
    have hlt' := q.isLt
    omega

/-- Capacity in each part gives an actual disjoint arrangement of
the prescribed pools. -/
theorem pair_arrangement_nonempty (m n h u v : ℕ) (hu : h*u ≤ m) (hv : h*v ≤ n) :
    (pairArrangements m n h u v).Nonempty := by
  refine ⟨fun i => (intervalPool hu i, intervalPool hv i), mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩⟩
  · intro i j hij
    exact ⟨intervalPool_disjoint hu i j hij, intervalPool_disjoint hv i j hij⟩
  · intro i
    refine mem_product.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩,
      mem_powersetCard.mpr ⟨subset_univ _, ?_⟩⟩
    · simp [intervalPool]
    · simp [intervalPool]

/-- Keep the union counts in the two coordinates. -/
def pairTargetUnion {m n h : ℕ} (Y : Fin h → RowPair m n) : RowPair m n :=
  (univ.biUnion fun i => (Y i).1, univ.biUnion fun i => (Y i).2)

theorem rankPairRow_union {a : Parameters} (b : Split a) (hm : b.m ≤ a.n)
    {h : ℕ} (Y : Fin h → RowPair b.m b.N) :
    rankPairRow b hm (pairTargetUnion Y) = univ.biUnion (fun i => rankPairRow b hm (Y i)) := by
  ext x
  simp only [rankPairRow, pairTargetUnion, mem_union, mem_map, mem_biUnion, mem_univ, true_and]
  constructor
  · rintro (⟨y,⟨i,hi⟩,rfl⟩ | ⟨y,⟨i,hi⟩,rfl⟩)
    · exact ⟨i,Or.inl ⟨y,hi,rfl⟩⟩
    · exact ⟨i,Or.inr ⟨y,hi,rfl⟩⟩
  · rintro ⟨i,(⟨y,hi,rfl⟩ | ⟨y,hi,rfl⟩)⟩
    · exact Or.inl ⟨y,⟨i,hi⟩,rfl⟩
    · exact Or.inr ⟨y,⟨i,hi⟩,rfl⟩

private theorem pairMap_conditional_targets {a : Parameters} (b : Split a) (hm : b.m ≤ a.n)
    {h : ℕ} (Q : Fin h → RowPair b.m b.N) (k l : ℕ) :
    (Fintype.piFinset (fun i => (productSlice b.m b.N k l).filter (fitsPool (Q i)))).map
      (poolRankEquiv b hm h).toEmbedding =
      Fintype.piFinset (fun i => targetSliceInPool b.m k l (rankPairRow b hm (Q i))) := by
  classical
  ext Y
  rw [mem_map_equiv]
  have he (i : Fin h) : rankPairRow b hm ((poolRankEquiv b hm h).symm Y i) = Y i :=
    congrFun ((poolRankEquiv b hm h).apply_symm_apply Y) i
  simp only [Fintype.mem_piFinset]
  apply forall_congr'
  intro i
  rw [← rankPairRow_map_targetSlice]
  constructor
  · intro hY
    exact mem_map.mpr ⟨_,hY,he i⟩
  · intro hY
    obtain ⟨Z,hZ,hZY⟩ := mem_map.mp hY
    have h' : rankPairRow b hm Z = rankPairRow b hm ((poolRankEquiv b hm h).symm Y i) :=
      hZY.trans (he i).symm
    exact (rankPairRow_injective b hm h') ▸ hZ

/-- Uniform coordinate pools and uniform targets within them give the
uniform coordinate product slice for their union. -/
theorem pair_arrangement_reference_union {a : Parameters} (b : Split a) (hm : b.m ≤ a.n)
    {h u v k l : ℕ} {Q : Fin h → RowPair b.m b.N}
    (hQ : Q ∈ pairArrangements b.m b.N h u v) (hku : k ≤ u) (hlv : l ≤ v)
    (F : RowPair b.m b.N → ℝ) :
    (𝔼 P ∈ pairArrangements b.m b.N h u v,
      𝔼 Y ∈ Fintype.piFinset (fun i => (productSlice b.m b.N k l).filter (fitsPool (P i))),
        F (pairTargetUnion Y)) =
      𝔼 X ∈ productSlice b.m b.N (h*k) (h*l), F X := by
  classical
  let e := rankPairEquiv b hm
  let E := poolRankEquiv b hm h
  have hQ' : E Q ∈ disjointPoolArrangements a.n b.m h u v := by
    rw [← rankPairRow_map_arrangement b hm]
    exact mem_map_of_mem E.toEmbedding hQ
  let ψ (X : Row a.n) := F (e.symm X)
  have hQtarget : (Fintype.piFinset (fun i =>
      (productSlice b.m b.N k l).filter (fitsPool (Q i)))).Nonempty := by
    have hq := (mem_filter.mp hQ).2.2
    have h (i : Fin h) : ((productSlice b.m b.N k l).filter (fitsPool (Q i))).Nonempty := by
      obtain ⟨h₁,h₂⟩ := mem_product.mp (hq i)
      obtain ⟨A,hA⟩ := powersetCard_nonempty.mpr (hku.trans_eq (mem_powersetCard.mp h₁).2.symm)
      obtain ⟨B,hB⟩ := powersetCard_nonempty.mpr (hlv.trans_eq (mem_powersetCard.mp h₂).2.symm)
      exact ⟨(A,B),mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp hA).2⟩,
          mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp hB).2⟩⟩,
        ⟨(mem_powersetCard.mp hA).1,(mem_powersetCard.mp hB).1⟩⟩⟩
    choose Y hY using h
    exact ⟨Y,Fintype.mem_piFinset.mpr hY⟩
  obtain ⟨Y,hY⟩ := hQtarget
  have hY' : E Y ∈ disjointPoolArrangements a.n b.m h k l := by
    rw [← rankPairRow_map_arrangement b hm]
    apply mem_map_of_mem E.toEmbedding
    obtain ⟨hd,_⟩ := (mem_filter.mp hQ).2
    refine mem_filter.mpr ⟨mem_univ _, ?_, fun i => (mem_filter.mp (Fintype.mem_piFinset.mp hY i)).1⟩
    intro i j hij
    have hi := (mem_filter.mp (Fintype.mem_piFinset.mp hY i)).2
    have hj := (mem_filter.mp (Fintype.mem_piFinset.mp hY j)).2
    exact ⟨(hd i j hij).1.mono hi.1 hj.1,(hd i j hij).2.mono hi.2 hj.2⟩
  have hinner (P : Fin h → RowPair b.m b.N) :
      (𝔼 Y ∈ Fintype.piFinset (fun i => targetSliceInPool b.m k l (E P i)), ψ (univ.biUnion Y)) =
        𝔼 Y ∈ Fintype.piFinset (fun i => (productSlice b.m b.N k l).filter (fitsPool (P i))),
          F (pairTargetUnion Y) := by
    change (𝔼 Y ∈ Fintype.piFinset (fun i => targetSliceInPool b.m k l (rankPairRow b hm (P i))),
      ψ (univ.biUnion Y)) = _
    rw [← pairMap_conditional_targets b hm, expect_map_embedding]
    apply expect_congr rfl
    intro Y _
    change F (e.symm (univ.biUnion fun i => rankPairRow b hm (Y i))) = _
    rw [← rankPairRow_union, show rankPairRow b hm (pairTargetUnion Y) = e (pairTargetUnion Y) from rfl,
      e.symm_apply_apply]
  have hFinal := uniform_targets_forget_pools hQ' hku hlv (fun Y => ψ (univ.biUnion Y))
  rw [uniform_target_union hY' ψ, ← rankPairRow_map_product b hm, expect_map_embedding,
    ← rankPairRow_map_arrangement b hm, expect_map_embedding] at hFinal
  refine (expect_congr rfl fun P _ => (hinner P).symm).trans ?_
  refine hFinal.trans ?_
  exact expect_congr rfl fun X _ => congrArg F (e.symm_apply_apply X)

end WindowRanks
