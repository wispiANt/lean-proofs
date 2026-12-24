module

public import EvenHulls.CloneLower
public import EvenHulls.Zono

@[expose] public section
noncomputable section
namespace EvenHulls
open Real Finset
variable {m : ℕ}

theorem gridSupport_width (hm : 4 ≤ m) (x : Point) :
    (∑ i ∈ range m, |det (pathEdge m i) x|) / 2 = gridSupport m x := by
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [pathEdge_det hm]
  rw [← mul_sum]
  unfold gridSupport
  ring

theorem gridSupport_max (hm : 4 ≤ m) (x : Point) :
    IsGreatest (det x '' cell m (radius m) 0 (-alpha m)) (gridSupport m x) := by
  rw [← gridSupport_width hm]
  have hr : 0 < radius m := by
    have := (alpha_trig hm).2
    unfold radius; positivity
  have h : ∀ y, |det y x| = |det x y| := fun y => by
    rw [show det y x = -det x y by unfold det; ring,abs_neg]
  simp_rw [h]
  exact cell_det_support hm hr _ _

theorem gridSupport_attained (hm : 4 ≤ m) (x : Point) :
    ∃ k < 2*m, det x (vertex m (radius m) 0 (-alpha m) k) = gridSupport m x ∧
      ∀ y, det y (vertex m (radius m) 0 (-alpha m) k) ≤ gridSupport m y := by
  let v := vertex m (radius m) 0 (-alpha m)
  obtain ⟨i,hi,hmax⟩ := (range (2*m)).exists_max_image (fun j => det x (v j))
    ⟨0, mem_range.mpr (by omega)⟩
  have hi' : v i ∈ cell m (radius m) 0 (-alpha m) :=
    subset_convexHull ℝ _ ⟨i,mem_range.mp hi,rfl⟩
  have hl : ∀ y, det y (v i) ≤ gridSupport m y := fun y =>
    (gridSupport_max hm y).2 ⟨v i,hi',rfl⟩
  refine ⟨i,mem_range.mp hi,le_antisymm (hl x) ?_,hl⟩
  obtain ⟨z,hz,hze⟩ := (gridSupport_max hm x).1
  rw [← hze]
  have hlin : IsLinearMap ℝ (det x) := by
    constructor <;> intros <;> simp [det] <;> ring
  refine convexHull_min ?_ (convex_halfSpace_le hlin (det x (v i))) hz
  rintro _ ⟨j,hj,rfl⟩
  exact hmax j (mem_range.mpr hj)

theorem gridSupport_step (hm : 4 ≤ m) (v : Point) (hv : v ∈ grid m 0 0) :
    gridSupport m v ≤ base m := by
  obtain ⟨k,hk,he,_⟩ := gridSupport_attained hm v
  rw [← he]
  obtain ⟨i,hi,rfl⟩ := hv
  simp only [zero_add,add_zero]
  unfold base
  split
  · have hr : 0 < radius m := by
      have := (alpha_trig hm).2
      unfold radius; positivity
    have hd : det (unit (i * (π/m))) (vertex m (radius m) 0 (-alpha m) k) =
        radius m * sin ((-alpha m + k * (π/m)) - i * (π/m)) := by
      rw [sin_sub]
      simp [det,unit,vertex]; ring
    rw [hd]
    exact mul_le_of_le_one_right hr.le (sin_le_one _)
  next h =>
    have hm' : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have ht : 2 * ((m/2 : ℕ) : ℝ) = m := by exact_mod_cast (show 2*(m/2) = m by omega)
    have he : ((m/2 : ℕ) : ℝ) * (π/m) = π/2 := by
      field_simp
      linarith
    have hg : unit (i * (π/m) + π/2) ∈ grid m 0 0 := by
      rw [← grid_shift hm 0 0 i]
      exact ⟨m/2,show m/2 < 2*m by omega,by simp [he]⟩
    obtain ⟨j,hj,he'⟩ := hg
    simp only [zero_add,add_zero] at he'
    have hx := normal_outer hm (i := j) hj 0
      (show vertex m (radius m) 0 (-alpha m) k ∈ cell m (radius m) 0 (-alpha m) from
        subset_convexHull ℝ _ ⟨k,hk,rfl⟩)
    rw [he'] at hx
    simp [dot,unit,cos_add,sin_add] at hx
    simp [det,unit]
    linarith

end EvenHulls
