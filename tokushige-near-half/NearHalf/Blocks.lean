module

public import NearHalf.Pair

@[expose] public section

/-! The exact within-block problem, following Tokushige §4.2. -/
open EF Finset
namespace NearHalf
variable {n N x : ℕ} {C U : PointSet n} {F : Family n} {e : Fin N ↪ Fin n}

theorem fiber_anti (fr : Frame C e) (ha : Antichain F) (hu : U ⊆ C) :
    Antichain (fiber e F U) := by
  intro X hx Y hy s
  exact join_inj fr hu (ha _ (mem_fiber.mp hx) _ (mem_fiber.mp hy)
    (union_subset_union Subset.rfl (map_subset_map.mpr s)))

theorem fiber_ordered (fr : Frame C e) (ha : Antichain F) (hu : U ⊂ C) :
    Ordered (fiber e F U) (fiber e F C) := by
  intro X hx Y hy s
  have eq := ha _ (mem_fiber.mp hx) _ (mem_fiber.mp hy)
    (union_subset_union hu.1 (map_subset_map.mpr s))
  have a := frame_trace fr hu.1 X
  rw [eq,frame_trace fr Subset.rfl] at a
  exact hu.2 a.le

theorem star_bound (fr : Frame C e) (ha : Antichain F) (hs : F ⊆ omissions C 0) :
    F.card ≤ central N ∧ (central N ≤ F.card →
      F = layer C 0 (C.card+N/2) ∨ F = layer C 0 (C.card+mid N)) := by
  have cover : F = (fiber e F C).image (joinTail e C) := by
    ext X
    constructor
    · intro hx
      obtain ⟨Y,hy⟩ := frame_cover fr X
      have h := (mem_filter.mp (hs hx)).2
      have sub : C ⊆ X := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega))
      rw [inter_eq_right.mpr sub] at hy
      exact mem_image.mpr ⟨Y,mem_fiber.mpr (hy.symm ▸ hx),hy⟩
    intro h
    obtain ⟨Y,hy,rfl⟩ := mem_image.mp h
    exact mem_fiber.mp hy
  have count : F.card = (fiber e F C).card := by
    exact (congrArg card cover).trans (card_image_of_injective _ (join_inj fr Subset.rfl))
  have full (j) (h : fiber e F C = level N j) : F = layer C 0 (C.card+j) := by
    ext X
    obtain ⟨Y,hy⟩ := frame_cover fr X
    constructor
    · intro hx
      have hx' := hs hx
      rw [cover,h] at hx
      obtain ⟨Z,hz,rfl⟩ := mem_image.mp hx
      exact mem_filter.mpr ⟨hx',by rw [frame_size fr Subset.rfl,mem_level.mp hz]⟩
    intro hx
    obtain ⟨hm,hk⟩ := mem_layer.mp hx
    have sub : C ⊆ X := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega))
    rw [inter_eq_right.mpr sub] at hy
    rw [← hy,frame_size fr Subset.rfl] at hk
    rw [cover,h]
    exact mem_image.mpr ⟨Y,mem_level.mpr (by omega),hy⟩
  have opt := sperner (fiber_anti fr ha Subset.rfl)
  rw [count]
  exact ⟨opt.1,fun he => (opt.2 he).imp (full _) (full _)⟩

theorem trace_cases {X : PointSet n} (hx : X ∈ omissions C 1) :
    X ∩ C = C ∨ ∃ i ∈ C, X ∩ C = C.erase i := by
  have h := (mem_filter.mp hx).2
  rcases (show (C \ X).card = 0 ∨ (C \ X).card = 1 by omega) with he|he
  · exact .inl (inter_eq_right.mpr (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp he)))
  obtain ⟨i,hi⟩ := card_eq_one.mp he
  have hit := mem_sdiff.mp (show i ∈ C \ X by rw [hi]; simp)
  refine .inr ⟨i,hit.1,?_⟩
  ext z
  have h' : z ∈ C ∧ z ∉ X ↔ z = i := by rw [← mem_sdiff,hi,mem_singleton]
  simp only [mem_inter,mem_erase]
  tauto

theorem one_cover (fr : Frame C e) (hs : F ⊆ omissions C 1) :
    F.card ≤ (∑ i ∈ C, (fiber e F (C.erase i)).card) + (fiber e F C).card := by
  let A := fun i => (fiber e F (C.erase i)).image (joinTail e (C.erase i))
  let B := (fiber e F C).image (joinTail e C)
  have sub : F ⊆ C.biUnion A ∪ B := by
    intro X hx
    obtain ⟨Y,hy⟩ := frame_cover fr X
    rcases trace_cases (hs hx) with eq|⟨i,hi,eq⟩
    · rw [eq] at hy
      exact mem_union.mpr (.inr (mem_image.mpr ⟨Y,mem_fiber.mpr (hy.symm ▸ hx),hy⟩))
    rw [eq] at hy
    exact mem_union.mpr (.inl (mem_biUnion.mpr
      ⟨i,hi,mem_image.mpr ⟨Y,mem_fiber.mpr (hy.symm ▸ hx),hy⟩⟩))
  apply (card_le_card sub).trans
  apply (card_union_le _ _).trans
  exact Nat.add_le_add (card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)) card_image_le

theorem one_bound (fr : Frame C e) (ha : Antichain F) (hs : F ⊆ omissions C 1)
    (hc : 2 ≤ C.card) (hn : 2 ≤ N) :
    F.card ≤ C.card*central N+second N ∧ (C.card*central N+second N ≤ F.card →
      Uniform (C.card-1+mid N) F) := by
  let A := fun i => fiber e F (C.erase i)
  let B := fiber e F C
  have pair (i) (hi : i ∈ C) : C.card*(A i).card+B.card ≤ C.card*central N+second N ∧
      (C.card*central N+second N ≤ C.card*(A i).card+B.card →
        A i = level N (mid N) ∧ B = level N (mid N-1)) :=
    pair_bound hn hc (fiber_anti fr ha (erase_subset i C)) (fiber_anti fr ha Subset.rfl)
      (fiber_ordered fr ha (erase_ssubset hi))
  obtain ⟨i,hi,maxi⟩ := exists_max_image C (fun i => (A i).card) (card_pos.mp (by omega))
  have sum : (∑ j ∈ C, (A j).card) ≤ C.card*(A i).card := by
    simpa using sum_le_sum (s := C) maxi
  have cover : F.card ≤ (∑ j ∈ C, (A j).card) + B.card := one_cover fr hs
  have p := (pair i hi).1
  refine ⟨by omega,fun eq X hx => ?_⟩
  have all (j) (hj : j ∈ C) : A j = level N (mid N) ∧ B = level N (mid N-1) := by
    have same : (A j).card = (A i).card := by
      apply (maxi j hj).eq_or_lt.resolve_right
      intro lt
      have g := sum_lt_sum maxi ⟨j,hj,lt⟩
      rw [sum_const,smul_eq_mul] at g
      omega
    apply (pair j hj).2
    rw [same]; omega
  obtain ⟨Y,hy⟩ := frame_cover fr X
  have bounds := mid_bounds hn
  rcases trace_cases (hs hx) with e'|⟨j,hj,e'⟩
  · rw [e'] at hy
    have h : Y ∈ B := mem_fiber.mpr (hy.symm ▸ hx)
    rw [(all i hi).2,mem_level] at h
    rw [← hy,frame_size fr Subset.rfl]; omega
  rw [e'] at hy
  have h : Y ∈ A j := mem_fiber.mpr (hy.symm ▸ hx)
  rw [(all j hj).1,mem_level] at h
  rw [← hy,frame_size fr (erase_subset j C),card_erase_of_mem hj,h]

end NearHalf
