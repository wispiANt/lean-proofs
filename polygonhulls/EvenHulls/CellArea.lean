module

public import EvenHulls.Disk
public import EvenHulls.CutsFan
public import EvenHulls.Extrude

@[expose] public section
noncomputable section
namespace EvenHulls
open Real Set MeasureTheory
open scoped Pointwise

theorem radius_pos {m : ℕ} (hm : 4 ≤ m) : 0 < radius m := by
  have := (alpha_trig hm).2
  unfold radius
  positivity

theorem vertex_det (m : ℕ) (r t : ℝ) (i j : ℕ) :
    det (vertex m r 0 t i) (vertex m r 0 t j) =
      r^2 * sin (((j:ℝ)-i)*(π/m)) := by
  rw [show ((j:ℝ)-i)*(π/m) = (t + j * (π/m)) - (t + i * (π/m)) by ring,sin_sub]
  simp [det,vertex,unit]
  ring

theorem three_sines (x y : ℝ) :
    sin x + sin y - sin (x+y) =
      4 * sin ((x+y)/2) * sin (x/2) * sin (y/2) := by
  rw [sin_add_sin,show sin (x+y) = 2 * sin ((x+y)/2) * cos ((x+y)/2) by
    simpa only [show 2*((x+y)/2) = x+y by ring] using sin_two_mul ((x+y)/2)]
  rw [← mul_sub,cos_sub_cos,show ((x-y)/2+(x+y)/2)/2 = x/2 by ring,
    show ((x-y)/2-(x+y)/2)/2 = -(y/2) by ring,sin_neg]
  ring

theorem positive_cell {m : ℕ} (hm : 4 ≤ m) {r : ℝ} (hr : 0 < r) (t : ℝ) :
    Fan.Positive (vertex m r 0 t) (2*m) := by
  have h : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have H (i j : ℕ) (hij : i < j) (hj : j < 2*m) :
      0 < sin ((((j:ℝ)-i)*(π/m))/2) := by
    have ha : 0 < (j:ℝ)-i := sub_pos.mpr (by exact_mod_cast hij)
    have hb : (j:ℝ)-i < 2*m := by
      have : (j:ℝ) < 2*m := by exact_mod_cast hj
      linarith [(Nat.cast_nonneg (α := ℝ) i)]
    apply sin_pos_of_pos_of_lt_pi (by positivity)
    apply (div_lt_iff₀ (show (0:ℝ) < 2 by norm_num)).mpr
    calc
      _ < 2*m*(π/m) := mul_lt_mul_of_pos_right hb (by positivity)
      _ = _ := by rw [mul_assoc,mul_div_cancel₀ _ h.ne',mul_comm]
  intro i j k hij hjk hk
  have he (a b c : Point) : Fan.turn a b c = det a b + det b c - det a c := by
    simp [Fan.turn,det]
    ring
  rw [he,vertex_det,vertex_det,vertex_det,← mul_add,← mul_sub]
  have he' : ((k:ℝ)-i)*(π/m) = (j-i:ℝ)*(π/m) + (k-j:ℝ)*(π/m) := by ring
  rw [he',three_sines,← he']
  have := H i j hij (by omega)
  have := H j k hjk hk
  have := H i k (by omega) hk
  positivity

theorem normalized_area {m : ℕ} (hm : 4 ≤ m) (t : ℝ) :
    volume.real (cell m (radius m) 0 t) = cellArea m := by
  have h := positive_cell hm (radius_pos hm) t
  have he : vertex m (radius m) 0 t (2*m) = vertex m (radius m) 0 t 0 := by
    simpa using vertex_period hm (radius m) 0 t 0
  unfold cell
  rw [Fan.closed_area (by omega) h he]
  have hd (i : ℕ) : det (vertex m (radius m) 0 t i) (vertex m (radius m) 0 t (i+1)) =
      (radius m)^2 * sin (2 * alpha m) := by
    rw [vertex_det,Nat.cast_add,Nat.cast_one,add_sub_cancel_left,one_mul]
    unfold alpha
    congr 2
    ring
  simp_rw [hd]
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,sin_two_mul,cellArea,tan_eq_sin_div_cos]
  have hc := (alpha_trig hm).2
  unfold radius
  push_cast
  field_simp

end EvenHulls
