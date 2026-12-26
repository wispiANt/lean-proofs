module
public import RadoDisk.Base
public import RadoDisk.Rays
public import RadoDisk.Halo
public import RadoDisk.Cost

/-! A greedy step at unit scale. -/
public section
noncomputable section
namespace DiskSelection
open MeasureTheory Metric Real

private theorem area_disk (c : ℂ) {r : ℝ} (h : 0 ≤ r) :
    volume.real (closedBall c r) = π * r^2 := by
  rw [measureReal_def, Complex.volume_closedBall, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal h, mul_comm]
  rfl

private theorem close_centers {c d : ℂ} {r s : ℝ}
    (h : ¬Disjoint (closedBall c r) (closedBall d s)) : dist c d ≤ r+s := by
  obtain ⟨z,hz,hz'⟩ := Set.not_disjoint_iff.mp h
  rw [mem_closedBall, dist_comm] at hz
  exact (dist_triangle _ z _).trans (add_le_add hz (mem_closedBall.mp hz'))

private theorem far_disjoint {c d x y : ℂ} {r s : ℝ} (hr : r ≤ 1) (hs : s ≤ 1)
    (hx : x ∈ closedBall c r) (hy : y ∈ closedBall d s) (h : 4 < dist x y) :
    Disjoint (closedBall c r) (closedBall d s) := by
  by_contra hn
  rw [mem_closedBall] at hx
  rw [mem_closedBall, dist_comm] at hy
  linarith [close_centers hn, dist_triangle4 x c d y]

private theorem halo_cover {c d : ℂ} {r s : ℝ} (hs : s ≤ 1)
    (h : ¬Disjoint (closedBall c r) (closedBall d s)) :
    closedBall d s ⊆ closedBall c (2+r) := by
  intro z hz
  have hd := close_centers h
  rw [dist_comm] at hd
  rw [mem_closedBall] at hz ⊢
  linarith [dist_triangle z d c]

variable {ι : Type} {c : ι → ℂ} {r : ι → ℝ} {s : Finset ι}

private def Progress (c : ι → ℂ) (r : ι → ℝ) (s : Finset ι) : Prop :=
  ∃ t u : Finset ι, t ⊆ s ∧ u ⊆ s ∧ u.card < s.card ∧
    (t : Set ι).PairwiseDisjoint (fun i => closedBall (c i) (r i)) ∧
    (∀ i ∈ t, ∀ j ∈ u, Disjoint (closedBall (c i) (r i)) (closedBall (c j) (r j))) ∧
    volume.real (disks c r s) ≤ 39/5 * volume.real (disks c r t) + volume.real (disks c r u)

private theorem discard {t : Finset ι} {E : Set ℂ} (ht : t ⊆ s) (hne : t.Nonempty)
    (hr : ∀ i ∈ s, 0 < r i)
    (hd : (t : Set ι).PairwiseDisjoint (fun i => closedBall (c i) (r i)))
    (hc : IsCompact E)
    (hcover : ∀ i ∈ t, ∀ j ∈ s, ¬Disjoint (closedBall (c i) (r i))
      (closedBall (c j) (r j)) → closedBall (c j) (r j) ⊆ E)
    (hcost : volume.real E ≤ 39/5 * volume.real (disks c r t)) : Progress c r s := by
  classical
  let u := s.filter (fun j => ∀ i ∈ t, Disjoint (closedBall (c i) (r i)) (closedBall (c j) (r j)))
  have hu : u ⊆ s := Finset.filter_subset _ _
  refine ⟨t,u,ht,hu,Finset.card_lt_card ⟨hu,?_⟩,hd,?_,?_⟩
  · obtain ⟨i,hi⟩ := hne
    intro h
    have he := (Finset.mem_filter.mp (h (ht hi))).2 i hi
    have hx : c i ∈ closedBall (c i) (r i) := mem_closedBall_self (hr i (ht hi)).le
    exact Set.disjoint_left.mp he hx hx
  · exact fun i hi j hj => (Finset.mem_filter.mp hj).2 i hi
  · have hsub : disks c r s ⊆ E ∪ disks c r u := by
      intro z hz
      obtain ⟨j,hj,hz⟩ := Set.mem_iUnion₂.mp hz
      by_cases h : j ∈ u
      · exact Or.inr (Set.mem_iUnion₂.mpr ⟨j,h,hz⟩)
      simp only [u, Finset.mem_filter, hj, true_and] at h
      push Not at h
      obtain ⟨i,hi,hn⟩ := h
      exact Or.inl (hcover i hi j hj hn hz)
    exact (measureReal_mono hsub (hc.union (compact_disks c r u)).measure_lt_top.ne).trans
      ((measureReal_union_le _ _).trans (add_le_add hcost le_rfl))

private theorem triple {i j k : ι} (hi : i ∈ s) (hj : j ∈ s) (hk : k ∈ s)
    (hr : ∀ i ∈ s, 0 < r i) (h1 : ∀ i ∈ s, r i ≤ 1)
    (hij : Disjoint (closedBall (c i) (r i)) (closedBall (c j) (r j)))
    (hik : Disjoint (closedBall (c i) (r i)) (closedBall (c k) (r k)))
    (hjk : Disjoint (closedBall (c j) (r j)) (closedBall (c k) (r k)))
    (hcost : volume.real (closedBall (c i) (2+r i) ∪
        (closedBall (c j) (2+r j) ∪ closedBall (c k) (2+r k))) ≤
        39/5 * (π*(r i)^2 + (π*(r j)^2 + π*(r k)^2))) : Progress c r s := by
  classical
  let t : Finset ι := {i,j,k}
  have ht : t ⊆ s := Finset.insert_subset hi (Finset.insert_subset hj (Finset.singleton_subset_iff.mpr hk))
  refine discard (E := closedBall (c i) (2+r i) ∪ (closedBall (c j) (2+r j) ∪ closedBall (c k) (2+r k))) ht ⟨i,by simp [t]⟩ hr ?_
    ((isCompact_closedBall _ _).union ((isCompact_closedBall _ _).union
      (isCompact_closedBall _ _))) ?_ ?_
  · simp only [t, Finset.coe_insert, Finset.coe_singleton, Set.pairwiseDisjoint_insert]
    refine ⟨⟨Set.pairwiseDisjoint_singleton _ _, ?_⟩,?_⟩
    · simpa using fun _ : j ≠ k => hjk
    · intro l hl _
      rcases hl with rfl | hl
      · exact hij
      · rw [Set.mem_singleton_iff] at hl
        subst l
        exact hik
  · intro l hl b hb hn x hx
    have hz := halo_cover (h1 b hb) hn hx
    simp only [t, Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl|rfl|rfl
    · exact Or.inl hz
    · exact Or.inr (Or.inl hz)
    · exact Or.inr (Or.inr hz)
  · have he : disks c r t = closedBall (c i) (r i) ∪
        (closedBall (c j) (r j) ∪ closedBall (c k) (r k)) := by
      simp [disks,t]
    rw [he, measureReal_union (Set.disjoint_union_right.mpr ⟨hij,hik⟩)
      (measurableSet_closedBall.union measurableSet_closedBall)
      (isCompact_closedBall _ _).measure_lt_top.ne
      ((isCompact_closedBall _ _).union (isCompact_closedBall _ _)).measure_lt_top.ne,
      measureReal_union hjk measurableSet_closedBall
      (isCompact_closedBall _ _).measure_lt_top.ne (isCompact_closedBall _ _).measure_lt_top.ne,
      area_disk _ (hr i hi).le, area_disk _ (hr j hj).le, area_disk _ (hr k hk).le]
    exact hcost

/-- At each stage select either the largest disk or three disjoint neighbors. -/
theorem normal_step : NormalStep := by
  classical
  intro ι c r s a ha ca ra hr h1
  change Progress c r s
  let N := s.filter fun i => ¬Disjoint (closedBall (c a) (r a)) (closedBall (c i) (r i))
  have sub : N ⊆ s := Finset.filter_subset _ _
  have center (i : ι) (hi : i ∈ N) : ‖c i‖ ≤ 1 + r i := by
    have h := close_centers (Finset.mem_filter.mp hi).2
    rwa [ca, ra, dist_zero_left] at h
  have reach (i : ι) (hi : i ∈ N) (x : ℂ) (hx : x ∈ closedBall (c i) (r i)) :
      ‖x‖ ≤ 1 + 2*r i := by
    rw [mem_closedBall,dist_eq_norm] at hx
    linarith [center i hi, norm_sub_norm_le x (c i)]
  by_cases h : volume.real (disks c r N) ≤ 39/5*π
  · refine discard (t := {a}) (Finset.singleton_subset_iff.mpr ha)
      (Finset.singleton_nonempty _) hr (by simp) (compact_disks c r N) ?_ ?_
    · intro i hi j hj hn x hx
      obtain rfl := Finset.mem_singleton.mp hi
      exact Set.mem_iUnion₂.mpr ⟨j,Finset.mem_filter.mpr ⟨hj,hn⟩,hx⟩
    · simpa [disks,area_disk _ (hr a ha).le,ra,area_disk _ (show (0:ℝ) ≤ 1 by norm_num)]
        using h
  have hzero : (0:ℂ) ∈ disks c r N := by
    have hx : (0:ℂ) ∈ closedBall (c a) (r a) := by
      rw [ca]
      exact mem_closedBall_self (hr a ha).le
    exact Set.mem_iUnion₂.mpr ⟨a,Finset.mem_filter.mpr
      ⟨ha,fun hd => Set.disjoint_left.mp hd hx hx⟩,hx⟩
  have hb : ∀ x ∈ disks c r N, ‖x‖ ≤ 3 := by
    intro x hx
    obtain ⟨i,hi,hx⟩ := Set.mem_iUnion₂.mp hx
    linarith [reach i hi x hx, h1 i (sub hi)]
  obtain ⟨x,hx,y,hy,z,hz,hxy,hxz,hyz,lx,ly,lz,hsum⟩ :=
    three_points (compact_disks c r N) hzero hb (lt_of_not_ge h)
  obtain ⟨i,hi,hx⟩ := Set.mem_iUnion₂.mp hx
  obtain ⟨j,hj,hy⟩ := Set.mem_iUnion₂.mp hy
  obtain ⟨k,hk,hz⟩ := Set.mem_iUnion₂.mp hz
  have ri := h1 i (sub hi)
  have rj := h1 j (sub hj)
  have rk := h1 k (sub hk)
  have xi := reach i hi x hx
  have yj := reach j hj y hy
  have zk := reach k hk z hz
  refine triple (sub hi) (sub hj) (sub hk) hr h1
    (far_disjoint ri rj hx hy hxy) (far_disjoint ri rk hx hz hxz)
    (far_disjoint rj rk hy hz hyz)
    (triple_cost (by linarith only [xi,lx]) (by linarith only [yj,ly])
      (by linarith only [zk,lz]) ri rj rk (center i hi) (center j hj) (center k hk) ?_)
  exact hsum.trans_le (add_le_add (add_le_add (pow_le_pow_left₀ (norm_nonneg x) xi 2)
    (pow_le_pow_left₀ (norm_nonneg y) yj 2)) (pow_le_pow_left₀ (norm_nonneg z) zk 2))

end DiskSelection
