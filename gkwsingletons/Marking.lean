module

public import Target

@[expose] public section

namespace CubeWeighted

open scoped Classical

noncomputable def Z (d : ℕ) (t : ℝ) : ℝ :=
  ∑ P ∈ (gkwPartitions 2 d {0,1,2} Set.univ).toFinset, t ^ gkwCount P 0

theorem Z_deriv (d : ℕ) (t : ℝ) :
    HasDerivAt (Z d)
      (∑ P ∈ (gkwPartitions 2 d {0,1,2} Set.univ).toFinset,
        (gkwCount P 0 : ℝ) * t ^ (gkwCount P 0 - 1)) t :=
  HasDerivAt.fun_sum (A := fun P x => x ^ gkwCount P 0)
    (fun _ _ => hasDerivAt_pow _ _)

theorem Z_one (d : ℕ) : Z d 1 = gkwF 2 d {0,1,2} := by
  unfold Z gkwF
  rw [Set.ncard_eq_toFinset_card]
  simp

variable {d : ℕ}

theorem cube_zero_iff {C : Set (GKWPoint 2 d)} :
    gkwCube C 0 ↔ ∃ i, C = {i} := by
  constructor
  · rintro ⟨S,i,h,rfl⟩
    rw [Finset.card_eq_zero.mp h]
    exact ⟨i, by ext x; simp [funext_iff]⟩
  · rintro ⟨i,rfl⟩
    exact ⟨∅,i,rfl, by ext x; simp [funext_iff]⟩

private theorem singleton_dim {i : GKWPoint 2 d} {r : ℕ} (h : gkwCube {i} r) : r = 0 := by
  obtain ⟨S,a,rfl,eq⟩ := h
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro j hj
  have ht (b : Fin 2) : Function.update a j b = i := by
    apply Set.mem_singleton_iff.mp
    rw [eq]
    intro k hk
    exact Function.update_of_ne (show k ≠ j by rintro rfl; contradiction) _ _
  have hh := congrFun ((ht 0).trans (ht 1).symm) j
  simp at hh

theorem Z_zero (d : ℕ) : Z d 0 = gkwF 2 d {1,2} := by
  let A := gkwPartitions 2 d {1,2} Set.univ
  let B := gkwPartitions 2 d {0,1,2} Set.univ
  have eq : B.toFinset.filter (fun P => gkwCount P 0 = 0) = A.toFinset := by
    ext P
    simp only [Finset.mem_filter, Set.mem_toFinset, gkwCount,
      Set.ncard_eq_zero (Set.toFinite _), Set.eq_empty_iff_forall_notMem]
    constructor
    · rintro ⟨hp,hz⟩
      refine ⟨?_,hp.2⟩
      intro C hc
      obtain ⟨r,hr,cr⟩ := hp.1 C hc
      rcases Set.mem_insert_iff.mp hr with rfl|hr
      · exact (hz C ⟨hc,cr⟩).elim
      · exact ⟨r,hr,cr⟩
    · intro hp
      refine ⟨⟨?_,hp.2⟩,?_⟩
      · intro C hc
        obtain ⟨r,hr,cr⟩ := hp.1 C hc
        exact ⟨r,Set.mem_insert_of_mem _ hr,cr⟩
      · rintro C ⟨hc,hz⟩
        obtain ⟨i,rfl⟩ := cube_zero_iff.mp hz
        obtain ⟨r,hr,cr⟩ := hp.1 _ hc
        simp [singleton_dim cr] at hr
  change (∑ P ∈ B.toFinset, (0:ℝ) ^ gkwCount P 0) = (A.ncard:ℝ)
  have card : (B.toFinset.filter fun P => gkwCount P 0 = 0).card = A.ncard := by
    rw [← Set.ncard_coe_finset, eq, Set.coe_toFinset]
  simp only [zero_pow_eq, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, card]

private theorem marked_count (P : Set (Set (GKWPoint 2 d))) (t : ℝ) :
    (gkwCount P 0 : ℝ) * t ^ (gkwCount P 0 - 1) =
      ∑ i : GKWPoint 2 d, if {i} ∈ P then t ^ (gkwCount P 0 - 1) else 0 := by
  let S := Finset.univ.filter fun i : GKWPoint 2 d => ({i} : Set _) ∈ P
  have eq : {C ∈ P | gkwCube C 0} = (fun i => ({i} : Set _)) '' (↑S : Set _) := by
    ext C
    simp [cube_zero_iff,S]
    grind
  have h : gkwCount P 0 = S.card := by
    rw [gkwCount, eq, Set.ncard_image_of_injective _ Set.singleton_injective,
      Set.ncard_coe_finset]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, h]

private theorem add_point {i : GKWPoint 2 d} {P : Set (Set (GKWPoint 2 d))}
    (h : P ∈ gkwPartitions 2 d {0,1,2} (Set.univ \ {i})) :
    insert {i} P ∈ gkwPartitions 2 d {0,1,2} Set.univ ∧ {i} ∉ P ∧
      gkwCount (insert {i} P) 0 = gkwCount P 0 + 1 := by
  have miss : i ∉ ⋃₀ P := by simp [h.2.2]
  have ni : ({i} : Set _) ∉ P := fun hi => miss ⟨_,hi,rfl⟩
  have z : gkwCube {i} 0 := cube_zero_iff.mpr ⟨_,rfl⟩
  refine ⟨⟨?_,?_,?_⟩,ni,?_⟩
  · intro C hc
    rcases Set.mem_insert_iff.mp hc with rfl|hc
    · exact ⟨0,by simp,z⟩
    · exact h.1 C hc
  · exact (Set.pairwise_insert_of_symm_of_notMem ni).mpr
      ⟨h.2.1,fun C hc => Set.disjoint_singleton_left.mpr fun hi => miss ⟨C,hc,hi⟩⟩
  · rw [Set.sUnion_insert,h.2.2]
    ext x
    simp
  · have eq : {C ∈ insert {i} P | gkwCube C 0} = insert {i} {C ∈ P | gkwCube C 0} := by
      ext C
      simp only [Set.mem_ofPred_eq,Set.mem_insert_iff]
      grind
    rw [gkwCount, eq, Set.ncard_insert_of_notMem (fun h => ni h.1)]
    rfl

private theorem remove_point {i : GKWPoint 2 d} {P : Set (Set (GKWPoint 2 d))}
    (h : P ∈ gkwPartitions 2 d {0,1,2} Set.univ) (hi : {i} ∈ P) :
    P \ {{i}} ∈ gkwPartitions 2 d {0,1,2} (Set.univ \ {i}) := by
  refine ⟨fun C hc => h.1 C hc.1,h.2.1.mono Set.sdiff_subset,?_⟩
  ext x
  constructor
  · rintro ⟨C,hc,hx⟩
    exact ⟨Set.mem_univ _,Set.disjoint_left.mp (h.2.1 hc.1 hi hc.2) hx⟩
  · intro hx
    obtain ⟨C,hc,hxC⟩ := Set.mem_sUnion.mp (h.2.2.symm ▸ Set.mem_univ x : x ∈ ⋃₀ P)
    exact ⟨C,⟨hc,fun (eq : C = {i}) => hx.2 (eq ▸ hxC)⟩,hxC⟩

theorem Z_mark (d : ℕ) (t : ℝ) :
    HasDerivAt (Z d) (∑ i : GKWPoint 2 d,
      ∑ P ∈ (gkwPartitions 2 d {0,1,2} (Set.univ \ {i})).toFinset, t ^ gkwCount P 0) t := by
  have h := Z_deriv d t
  simp_rw [marked_count] at h
  rw [Finset.sum_comm] at h
  convert h using 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun P _ => insert {i} P) ?_ ?_ ?_ ?_
  · intro P hp
    exact Finset.mem_filter.mpr ⟨Set.mem_toFinset.mpr
      (add_point (Set.mem_toFinset.mp hp)).1,Set.mem_insert _ _⟩
  · intro P hp Q hq heq
    have a := (add_point (Set.mem_toFinset.mp hp)).2.1
    have b := (add_point (Set.mem_toFinset.mp hq)).2.1
    ext C
    have := Set.ext_iff.mp heq C
    simp only [Set.mem_insert_iff] at this
    grind
  · intro Q hq
    obtain ⟨hm,hi⟩ := Finset.mem_filter.mp hq
    refine ⟨Q \ {{i}},Set.mem_toFinset.mpr (remove_point (Set.mem_toFinset.mp hm) hi),?_⟩
    ext C
    simp
    grind
  · intro P hp
    rw [(add_point (Set.mem_toFinset.mp hp)).2.2,Nat.add_sub_cancel]

end CubeWeighted
