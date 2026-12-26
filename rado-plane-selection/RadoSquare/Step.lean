module
public import RadoSquare.Corner
public section
noncomputable section
namespace SquareSelection
open MeasureTheory Metric

theorem normal_step : NormalStep := by
  classical
  intro ι c r s a ha ca ra hr h1
  suffices Progress c r s from this
  by_contra no
  have gap := missing (c := c) (r := r) (s := s) ⟨hr,h1⟩ no
  let N := s.filter fun i => dist (c i) 0 ≤ 1 + r i
  have eq : squares c r N = nearSet c r s := by
    ext z
    simp [squares,N,nearSet,and_assoc]
  have hc : IsCompact (nearSet c r s) := eq ▸ compact_squares c r N
  have hn : Earn (nearSet c r s) (volume.real (nearSet c r s)) :=
    ⟨_,Set.Subset.rfl,hc.measurableSet,hc.measure_lt_top.ne,le_rfl⟩
  have inside : nearSet c r s ⊆ closedBall (0 : Pt) 3 := by
    rintro z ⟨i,hi,h,hz⟩
    rw [mem_closedBall] at hz ⊢
    linarith [h1 i hi,dist_triangle z (c i) 0]
  have cost := (hn.add gap inside Set.sdiff_subset (fun _ x y => y.2 x)).total
    (isCompact_closedBall _ _)
  rw [area _ (by norm_num)] at cost
  apply no
  refine discard (t := {a}) (Finset.singleton_subset_iff.mpr ha)
    (Finset.singleton_nonempty _) hr (by simp) hc ?_ ?_
  · intro i hi j hj hn' x hx
    obtain rfl := Finset.mem_singleton.mp hi
    have h := close_centers hn'
    rw [ca,ra,dist_comm] at h
    exact ⟨j,hj,h,hx⟩
  · simp only [squares,Finset.set_biUnion_singleton,ra,area _ (show (0:ℝ) ≤ 1 by norm_num)]
    linarith

/-- Closed coordinate squares, with arbitrary positive half-sides. -/
theorem hundred_over_829 {ι : Type} [Finite ι] (c : ι → ℝ × ℝ)
    (r : ι → ℝ) (hr : ∀ i, 0 < r i) :
    ∃ t : Finset ι, (t : Set ι).PairwiseDisjoint (fun i => closedBall (c i) (r i)) ∧
      (100/829)*volume.real (⋃ i, closedBall (c i) (r i)) ≤
        volume.real (⋃ i ∈ t, closedBall (c i) (r i)) := by
  let := Fintype.ofFinite ι
  obtain ⟨t,_,hd,h⟩ := select_squares normal_step c r hr Finset.univ
  exact ⟨t,hd,by simpa [squares] using h⟩

end SquareSelection
