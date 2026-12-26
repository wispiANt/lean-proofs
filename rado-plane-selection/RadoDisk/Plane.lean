module

public import RadoDisk.Selection
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Return to the standard Euclidean plane and include zero-radius disks. -/
public section
noncomputable section
namespace DiskSelection
open MeasureTheory Metric

/-- Discard zero-radius disks before the normalization, since their finite union is null. -/
private theorem discard_zero (step : NormalStep) {ι : Type} [Finite ι]
    (c : ι → ℂ) (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i) :
    ∃ t : Finset ι, (t : Set ι).PairwiseDisjoint (fun i => closedBall (c i) (r i)) ∧
      (5/39)*volume.real (⋃ i, closedBall (c i) (r i)) ≤ volume.real (disks c r t) := by
  classical
  let := Fintype.ofFinite ι
  let s := Finset.univ.filter (fun i => 0 < r i)
  let R := fun i => if 0 < r i then r i else 1
  have hR : ∀ i, 0 < R i := by
    intro i
    unfold R
    split <;> first | assumption | exact zero_lt_one
  have hs (i : ι) : i ∈ s ↔ 0 < r i := by simp [s]
  have he {i : ι} (hi : i ∈ s) : R i = r i := ite_eq_left ((hs i).mp hi)
  have hfull : volume.real (⋃ i, closedBall (c i) (r i)) = volume.real (disks c R s) := by
    apply measureReal_congr
    have hn : ∀ᵐ z ∂volume, z ∉ Set.range c := by
      simpa only [ae_iff, not_not, Set.ofPred_mem_eq] using
        (Set.finite_range c).measure_zero volume
    filter_upwards [hn] with z hz
    simp only [disks, Set.mem_iUnion]
    constructor
    · rintro ⟨i, hi⟩
      rcases (hr i).eq_or_lt with h | h
      · rw [← h, closedBall_zero, Set.mem_singleton_iff] at hi
        exact False.elim (hz ⟨i, hi.symm⟩)
      exact ⟨i, (hs i).mpr h, by rwa [he ((hs i).mpr h)]⟩
    · rintro ⟨i, hi, hm⟩
      exact ⟨i, by rwa [← he hi]⟩
  obtain ⟨t, ht, hp, ha⟩ := select_disks step c R hR s
  refine ⟨t, ?_, ?_⟩
  · intro i hi j hj hij
    have h := hp hi hj hij
    simpa only [Function.onFun, he (ht hi), he (ht hj)] using h
  · have heq : disks c r t = disks c R t := by
      unfold disks
      exact Set.iUnion_congr fun i => Set.iUnion_congr fun hi => by rw [he (ht hi)]
    rwa [hfull, heq]

/-- The disk selection estimate for an arbitrary finite family in the Euclidean plane.
Distinct selected indices cannot share even a boundary point. -/
theorem select_plane (step : NormalStep) {ι : Type} [Finite ι]
    (c : ι → EuclideanSpace ℝ (Fin 2)) (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i) :
    ∃ t : Finset ι, (t : Set ι).PairwiseDisjoint (fun i => closedBall (c i) (r i)) ∧
      (5/39)*volume.real (⋃ i, closedBall (c i) (r i)) ≤
        volume.real (⋃ i ∈ t, closedBall (c i) (r i)) := by
  let e := Complex.orthonormalBasisOneI.repr.symm
  let C := fun i => e (c i)
  have pre (i : ι) : closedBall (c i) (r i) = e ⁻¹' closedBall (C i) (r i) := by
    ext x
    rw [Set.mem_preimage, mem_closedBall, mem_closedBall, e.isometry.dist_eq]
  have area {S : Set ℂ} (hs : IsCompact S) :
      volume.real (e ⁻¹' S) = volume.real S := by
    rw [measureReal_def, measureReal_def,
      e.measurePreserving.measure_preimage hs.measurableSet.nullMeasurableSet]
  obtain ⟨t, hp, ha⟩ := discard_zero step C r hr
  refine ⟨t, ?_, ?_⟩
  · intro i hi j hj hij
    change Disjoint (closedBall (c i) (r i)) (closedBall (c j) (r j))
    rw [pre, pre]
    exact Set.disjoint_left.mpr fun x hx hx' => Set.disjoint_left.mp (hp hi hj hij) hx hx'
  · have hall : IsCompact (⋃ i, closedBall (C i) (r i)) :=
      isCompact_iUnion fun _ => isCompact_closedBall _ _
    simp only [pre, ← Set.preimage_iUnion]
    rw [area hall]
    change _ ≤ volume.real (e ⁻¹' disks C r t)
    rw [area (compact_disks C r t)]
    exact ha

end DiskSelection
