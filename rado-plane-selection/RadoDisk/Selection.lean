module

public import RadoDisk.Base
public import Mathlib.Tactic.Linarith

/-! Transfer a normalized selection step to arbitrary radii, then iterate it. -/
public section
noncomputable section
namespace DiskSelection
open MeasureTheory Metric

private theorem denormalize (step : NormalStep) {ι : Type} (c : ι → ℂ) (r : ι → ℝ)
    (s : Finset ι) (hs : s.Nonempty) (hr : ∀ i ∈ s, 0 < r i) :
    ∃ t u : Finset ι, t ⊆ s ∧ u ⊆ s ∧ u.card < s.card ∧
      (t : Set ι).PairwiseDisjoint (fun i => closedBall (c i) (r i)) ∧
      (∀ i ∈ t, ∀ j ∈ u, Disjoint (closedBall (c i) (r i)) (closedBall (c j) (r j))) ∧
      volume.real (disks c r s) ≤ 39/5 * volume.real (disks c r t) + volume.real (disks c r u) := by
  obtain ⟨a, ha, hmax⟩ := s.exists_max_image r hs
  have hpos := hr a ha
  let C := fun i => (r a)⁻¹ • (c i - c a)
  let R := fun i => r i / r a
  let F := fun z : ℂ => c a + r a • z
  have hf (z : ℂ) : F ((r a)⁻¹ • (z - c a)) = z := by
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
      volume.real (disks C R v) = |((r a)^2)⁻¹| * volume.real (disks c r v) := by
    have hp : disks C R v = F ⁻¹' disks c r v := by
      simp only [disks, Set.preimage_iUnion, pre]
    rw [hp, measureReal_def, measureReal_def]
    change (volume ((fun z : ℂ => r a • z) ⁻¹'
      ((fun z : ℂ => c a + z) ⁻¹' disks c r v))).toReal = _
    rw [Measure.addHaar_preimage_smul volume hpos.ne', measure_preimage_add,
      Complex.finrank_real_complex, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]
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
theorem select_disks (step : NormalStep) {ι : Type} (c : ι → ℂ) (r : ι → ℝ)
    (hr : ∀ i, 0 < r i) (s : Finset ι) :
    ∃ t : Finset ι, t ⊆ s ∧ (t : Set ι).PairwiseDisjoint (fun i => closedBall (c i) (r i)) ∧
      (5/39)*volume.real (disks c r s) ≤ volume.real (disks c r t) := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with hs | hs
    · subst s
      exact ⟨∅, Finset.empty_subset _, by simp, by simp [disks]⟩
    obtain ⟨t, u, ht, hu, hcard, hpair, hcross, hbound⟩ :=
      denormalize step c r s hs (fun i _ => hr i)
    obtain ⟨v, hv, hvpair, hvbound⟩ := ih u ⟨hu, fun h => hcard.not_ge (Finset.card_le_card h)⟩
    refine ⟨t ∪ v, Finset.union_subset ht (hv.trans hu), ?_, ?_⟩
    · rw [Finset.coe_union]
      exact hpair.union hvpair (fun i hi j hj _ => hcross i hi j (hv hj))
    have hd : Disjoint (disks c r t) (disks c r v) := by
      simp only [disks, Set.disjoint_iUnion_left, Set.disjoint_iUnion_right]
      exact fun j hj i hi => hcross i hi j (hv hj)
    have he : disks c r (t ∪ v) = disks c r t ∪ disks c r v := by
      ext z
      simp only [disks, Set.mem_iUnion, Finset.mem_union, Set.mem_union]
      aesop
    rw [he, measureReal_union hd (compact_disks c r v).measurableSet
        (compact_disks c r t).measure_lt_top.ne (compact_disks c r v).measure_lt_top.ne]
    linarith only [hbound, hvbound]

end DiskSelection
