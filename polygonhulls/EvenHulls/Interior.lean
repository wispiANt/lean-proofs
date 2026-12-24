module

public import EvenHulls.Geometry

@[expose] public section
noncomputable section
namespace EvenHulls
open Real Set MeasureTheory

theorem center_interior_of_diameters {K : Set Point} (hc : Convex ℝ K)
    (p u v : Point) (hd : det u v ≠ 0)
    (hu : p + u ∈ K) (hu' : p - u ∈ K)
    (hv : p + v ∈ K) (hv' : p - v ∈ K) : p ∈ interior K := by
  let a (z : Point) := det (z-p) v / det u v
  let b (z : Point) := det u (z-p) / det u v
  have ha : Continuous a := by unfold a det; fun_prop
  have hb : Continuous b := by unfold b det; fun_prop
  let U := {z | |a z| < 1/2} ∩ {z | |b z| < 1/2}
  have ho : IsOpen U := (isOpen_lt ha.abs continuous_const).inter
    (isOpen_lt hb.abs continuous_const)
  have hp : p ∈ U := by norm_num [U,a,b,det]
  refine interior_maximal (t := U) ?_ ho hp
  intro z hz
  change |a z| < 1/2 ∧ |b z| < 1/2 at hz
  obtain ⟨ha₁,ha₂⟩ := abs_lt.mp hz.1
  obtain ⟨hb₁,hb₂⟩ := abs_lt.mp hz.2
  have pair (w : Point) (x : ℝ) (hw : p+w ∈ K) (hw' : p-w ∈ K)
      (hl : -(1/2 : ℝ) < x) (hr : x < 1/2) : p + (2*x) • w ∈ K := by
    have he : p + (2*x) • w = (1/2 + x) • (p+w) + (1/2 - x) • (p-w) := by
      ext <;> simp <;> ring
    rw [he]
    exact hc hw hw' (by linarith) (by linarith) (by ring)
  have he : (1/2 : ℝ) • (p + (2*a z) • u) + (1/2 : ℝ) • (p + (2*b z) • v) = z := by
    have ha' : a z * det u v = det (z-p) v := div_mul_cancel₀ _ hd
    have hb' : b z * det u v = det u (z-p) := div_mul_cancel₀ _ hd
    ext
    · apply mul_right_cancel₀ hd
      simp only [Prod.fst_add,Prod.smul_fst,smul_eq_mul]
      calc
        _ = p.1 * det u v + u.1 * (a z * det u v) + v.1 * (b z * det u v) := by ring
        _ = _ := by rw [ha',hb']; simp [det]; ring
    · apply mul_right_cancel₀ hd
      simp only [Prod.snd_add,Prod.smul_snd,smul_eq_mul]
      calc
        _ = p.2 * det u v + u.2 * (a z * det u v) + v.2 * (b z * det u v) := by ring
        _ = _ := by rw [ha',hb']; simp [det]; ring
  rw [← he]
  exact hc (pair u _ hu hu' ha₁ ha₂) (pair v _ hv hv' hb₁ hb₂)
    (by norm_num) (by norm_num) (by norm_num)

theorem unit_pi (t : ℝ) : unit (t+π) = -unit t := by
  ext <;> simp [unit]

theorem diameter {m : ℕ} {i : ℕ} (hi : i < m) (r : ℝ) (p : Point) (t : ℝ) :
    p + r • unit (t + i * (π / m)) ∈ cell m r p t ∧
    p - r • unit (t + i * (π / m)) ∈ cell m r p t := by
  have h (j : ℕ) (hj : j < 2*m) : vertex m r p t j ∈ cell m r p t :=
    subset_convexHull ℝ _ ⟨j,hj,rfl⟩
  refine ⟨h i (by omega),?_⟩
  have h' := h (i+m) (by omega)
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  unfold vertex at h'
  rw [Nat.cast_add,add_mul,← add_assoc,mul_div_cancel₀ _ hm,unit_pi,smul_neg,← sub_eq_add_neg] at h'
  exact h'

theorem center_interior {m : ℕ} (hm : 4 ≤ m) {r : ℝ} (hr : 0 < r)
    (p : Point) (t : ℝ) : p ∈ interior (cell m r p t) := by
  obtain ⟨hu,hu'⟩ := diameter (m := m) (i := 0) (by omega) r p t
  obtain ⟨hv,hv'⟩ := diameter (m := m) (i := 1) (by omega) r p t
  simp only [Nat.cast_zero,zero_mul,add_zero,Nat.cast_one,one_mul] at hu hu' hv hv'
  refine center_interior_of_diameters (convex_convexHull ℝ _) _ _ _ ?_ hu hu' hv hv'
  have h : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have hs := sin_pos_of_pos_of_lt_pi (show 0 < π / m by positivity)
    (by simpa using div_lt_div_of_pos_left pi_pos (show (0:ℝ) < 1 by norm_num) (show (1:ℝ) < m by linarith))
  have he : det (r • unit t) (r • unit (t + π / m)) = r^2 * sin (π / m) := by
    conv_rhs => rw [show π / m = (t + π / m) - t by ring, sin_sub]
    simp [det,unit]
    ring
  rw [he]
  positivity

theorem area_cell_pos {m : ℕ} (hm : 4 ≤ m) {r : ℝ} (hr : 0 < r)
    (p : Point) (t : ℝ) : 0 < volume.real (cell m r p t) := by
  have hk : IsCompact (cell m r p t) :=
    ((finite_Iio (2*m)).image _).isCompact_convexHull ℝ
  exact ENNReal.toReal_pos ((isOpen_interior.measure_pos volume
    ⟨p,center_interior hm hr p t⟩).trans_le (measure_mono interior_subset)).ne'
      hk.measure_lt_top.ne

end EvenHulls
