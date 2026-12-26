module
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public section
noncomputable section
namespace SquareSelection
open MeasureTheory Metric
abbrev Pt := ℝ × ℝ

@[expose] def squares {ι : Type*} (c : ι → Pt) (r : ι → ℝ) (s : Finset ι) : Set Pt :=
  ⋃ i ∈ s, closedBall (c i) (r i)

@[expose] def NormalStep : Prop :=
  ∀ {ι : Type} (c : ι → Pt) (r : ι → ℝ) (s : Finset ι) (a : ι),
  a ∈ s → c a = 0 → r a = 1 → (∀ i ∈ s, 0 < r i) → (∀ i ∈ s, r i ≤ 1) →
  ∃ t u : Finset ι, t ⊆ s ∧ u ⊆ s ∧ u.card < s.card ∧
    (t : Set ι).PairwiseDisjoint (fun i => closedBall (c i) (r i)) ∧
    (∀ i ∈ t, ∀ j ∈ u, Disjoint (closedBall (c i) (r i)) (closedBall (c j) (r j))) ∧
    volume.real (squares c r s) ≤ 829/100 * volume.real (squares c r t) + volume.real (squares c r u)

theorem compact_squares {ι : Type*} (c : ι → Pt) (r : ι → ℝ) (s : Finset ι) :
    IsCompact (squares c r s) :=
  s.finite_toSet.isCompact_biUnion (fun _ _ => isCompact_closedBall _ _)

theorem denormalize (step : NormalStep) {ι : Type} (c : ι → Pt) (r : ι → ℝ)
    (s : Finset ι) (hs : s.Nonempty) (hr : ∀ i ∈ s, 0 < r i) :
    ∃ t u : Finset ι, t ⊆ s ∧ u ⊆ s ∧ u.card < s.card ∧
      (t : Set ι).PairwiseDisjoint (fun i => closedBall (c i) (r i)) ∧
      (∀ i ∈ t, ∀ j ∈ u, Disjoint (closedBall (c i) (r i)) (closedBall (c j) (r j))) ∧
      volume.real (squares c r s) ≤ 829/100 * volume.real (squares c r t) + volume.real (squares c r u) := by
  obtain ⟨a, ha, hmax⟩ := s.exists_max_image r hs
  have hpos := hr a ha
  let C := fun i => (r a)⁻¹ • (c i - c a)
  let R := fun i => r i / r a
  let F := fun z : Pt => c a + r a • z
  have hf (z : Pt) : F ((r a)⁻¹ • (z - c a)) = z := by
    unfold F
    rw [smul_inv_smul₀ hpos.ne', add_sub_cancel]
  have pre (i : ι) : closedBall (C i) (R i) = F ⁻¹' closedBall (c i) (r i) := by
    ext z
    have hdist : dist (F z) (c i) = r a * dist z (C i) := by
      calc
        _ = dist (F z) (F (C i)) := by rw [show F (C i) = c i from hf (c i)]
        _ = _ := by
          simp only [F, dist_add_left, dist_smul₀, Real.norm_eq_abs, abs_of_pos hpos]
    rw [Set.mem_preimage, mem_closedBall, mem_closedBall, hdist]
    exact (le_div_iff₀' hpos)
  have lift (i j : ι) (h : Disjoint (closedBall (C i) (R i)) (closedBall (C j) (R j))) :
      Disjoint (closedBall (c i) (r i)) (closedBall (c j) (r j)) := by
    rw [pre, pre] at h
    refine Set.disjoint_left.mpr fun z hz hz' => ?_
    rw [Set.disjoint_left] at h
    apply @h ((r a)⁻¹ • (z - c a))
    · rwa [Set.mem_preimage, hf]
    · rwa [Set.mem_preimage, hf]
  have scale (v : Finset ι) :
      volume.real (squares C R v) = |((r a)^2)⁻¹| * volume.real (squares c r v) := by
    have hp : squares C R v = F ⁻¹' squares c r v := by
      simp only [squares, Set.preimage_iUnion, pre]
    rw [hp, measureReal_def, measureReal_def]
    change (volume ((fun z : Pt => r a • z) ⁻¹'
      ((fun z : Pt => c a + z) ⁻¹' squares c r v))).toReal = _
    rw [Measure.addHaar_preimage_smul volume hpos.ne', measure_preimage_add,
      show Module.finrank ℝ Pt = 2 by simp [Pt, Module.finrank_prod], ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]
  obtain ⟨t, u, ht, hu, hcard, hpair, hcross, hbound⟩ :=
    step C R s a ha (by simp [C]) (div_self hpos.ne') (fun i hi => div_pos (hr i hi) hpos)
      (fun i hi => (div_le_one hpos).mpr (hmax i hi))
  refine ⟨t, u, ht, hu, hcard, fun i hi j hj hij => lift i j (hpair hi hj hij),
    fun i hi j hj => lift i j (hcross i hi j hj), ?_⟩
  rw [scale, scale, scale] at hbound
  apply le_of_mul_le_mul_left _ (show 0 < |((r a)^2)⁻¹| by positivity)
  linarith only [hbound]

/-- In each recursive call we add the area of the new selection to the area of
a disjoint selection in the remainder. The entire index type may be infinite. -/
theorem select_squares (step : NormalStep) {ι : Type} (c : ι → Pt) (r : ι → ℝ)
    (hr : ∀ i, 0 < r i) (s : Finset ι) :
    ∃ t : Finset ι, t ⊆ s ∧ (t : Set ι).PairwiseDisjoint (fun i => closedBall (c i) (r i)) ∧
      (100/829)*volume.real (squares c r s) ≤ volume.real (squares c r t) := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with hs | hs
    · subst s
      exact ⟨∅, Finset.empty_subset _, by simp, by simp [squares]⟩
    obtain ⟨t, u, ht, hu, hcard, hpair, hcross, hbound⟩ :=
      denormalize step c r s hs (fun i _ => hr i)
    obtain ⟨v, hv, hvpair, hvbound⟩ := ih u ⟨hu, fun h => hcard.not_ge (Finset.card_le_card h)⟩
    refine ⟨t ∪ v, Finset.union_subset ht (hv.trans hu), ?_, ?_⟩
    · rw [Finset.coe_union]
      exact hpair.union hvpair (fun i hi j hj _ => hcross i hi j (hv hj))
    have hd : Disjoint (squares c r t) (squares c r v) := by
      simp only [squares, Set.disjoint_iUnion_left, Set.disjoint_iUnion_right]
      exact fun j hj i hi => hcross i hi j (hv hj)
    have he : squares c r (t ∪ v) = squares c r t ∪ squares c r v := by
      ext z
      simp only [squares, Set.mem_iUnion, Finset.mem_union, Set.mem_union]
      aesop
    rw [he, measureReal_union hd (compact_squares c r v).measurableSet
        (compact_squares c r t).measure_lt_top.ne (compact_squares c r v).measure_lt_top.ne]
    linarith only [hbound, hvbound]


theorem close_centers {c d : Pt} {r s : ℝ}
    (h : ¬Disjoint (closedBall c r) (closedBall d s)) : dist c d ≤ r+s := by
  obtain ⟨z,hz,hz'⟩ := Set.not_disjoint_iff.mp h
  rw [mem_closedBall, dist_comm] at hz
  exact (dist_triangle _ z _).trans (add_le_add hz (mem_closedBall.mp hz'))

theorem far_disjoint {c d x y : Pt} {r s : ℝ} (hr : r ≤ 1) (hs : s ≤ 1)
    (hx : x ∈ closedBall c r) (hy : y ∈ closedBall d s) (h : 4 < dist x y) :
    Disjoint (closedBall c r) (closedBall d s) := by
  by_contra hn
  rw [mem_closedBall] at hx
  rw [mem_closedBall, dist_comm] at hy
  linarith [close_centers hn, dist_triangle4 x c d y]

theorem halo_cover {c d : Pt} {r s : ℝ} (hs : s ≤ 1)
    (h : ¬Disjoint (closedBall c r) (closedBall d s)) :
    closedBall d s ⊆ closedBall c (2+r) := by
  intro z hz
  have hd := close_centers h
  rw [dist_comm] at hd
  rw [mem_closedBall] at hz ⊢
  linarith [dist_triangle z d c]

variable {ι : Type} {c : ι → Pt} {r : ι → ℝ} {s : Finset ι}

@[expose] def Progress (c : ι → Pt) (r : ι → ℝ) (s : Finset ι) : Prop :=
  ∃ t u : Finset ι, t ⊆ s ∧ u ⊆ s ∧ u.card < s.card ∧
    (t : Set ι).PairwiseDisjoint (fun i => closedBall (c i) (r i)) ∧
    (∀ i ∈ t, ∀ j ∈ u, Disjoint (closedBall (c i) (r i)) (closedBall (c j) (r j))) ∧
    volume.real (squares c r s) ≤ 829/100 * volume.real (squares c r t) + volume.real (squares c r u)

theorem discard {t : Finset ι} {E : Set Pt} (ht : t ⊆ s) (hne : t.Nonempty)
    (hr : ∀ i ∈ s, 0 < r i)
    (hd : (t : Set ι).PairwiseDisjoint (fun i => closedBall (c i) (r i)))
    (hc : IsCompact E)
    (hcover : ∀ i ∈ t, ∀ j ∈ s, ¬Disjoint (closedBall (c i) (r i))
      (closedBall (c j) (r j)) → closedBall (c j) (r j) ⊆ E)
    (hcost : volume.real E ≤ 829/100 * volume.real (squares c r t)) : Progress c r s := by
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
  · have hsub : squares c r s ⊆ E ∪ squares c r u := by
      intro z hz
      obtain ⟨j,hj,hz⟩ := Set.mem_iUnion₂.mp hz
      by_cases h : j ∈ u
      · exact Or.inr (Set.mem_iUnion₂.mpr ⟨j,h,hz⟩)
      simp only [u, Finset.mem_filter, hj, true_and] at h
      push Not at h
      obtain ⟨i,hi,hn⟩ := h
      exact Or.inl (hcover i hi j hj hn hz)
    exact (measureReal_mono hsub (hc.union (compact_squares c r u)).measure_lt_top.ne).trans
      ((measureReal_union_le _ _).trans (add_le_add hcost le_rfl))


end SquareSelection
