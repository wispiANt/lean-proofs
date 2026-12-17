module
public import SeparableBalls.Packing

@[expose] public section
noncomputable section
namespace SeparableBalls
open MeasureTheory Metric Set
open scoped Pointwise
variable {d N : ℕ} (L : Frame d)

def rod (R : ℝ) := (fun t : ℝ => t • axis L) '' Icc 0 R

lemma rod_centers (hN : 1 < N) :
    centers (fun i : Fin N => (2*(i.val:ℝ)) • axis L) Finset.univ =
      rod L (2*((N:ℝ)-1)) := by
  let c := fun i : Fin N => (2*(i.val:ℝ)) • axis L
  let R := 2*((N:ℝ)-1)
  have hR : 0 < R := by
    unfold R
    have : (1:ℝ) < N := by exact_mod_cast hN
    linarith
  apply Subset.antisymm
  · apply convexHull_min _ ((convex_Icc (𝕜 := ℝ) 0 R).linear_image
      (LinearMap.toSpanSingleton ℝ _ (axis L)))
    rintro _ ⟨i,_,rfl⟩
    have hi : (i.val:ℝ)+1 ≤ N := by exact_mod_cast i.isLt
    exact ⟨2*(i.val:ℝ), ⟨by positivity, by unfold R; linarith⟩, rfl⟩
  · have h (i : Fin N) : c i ∈ centers c Finset.univ :=
      subset_convexHull ℝ _ (mem_image_of_mem _ (by simp))
    have h0 : (0 : Space d) ∈ centers c Finset.univ := by
      simpa [c] using h ⟨0,by omega⟩
    have h1 : R • axis L ∈ centers c Finset.univ := by
      simpa [c,R,Nat.cast_sub (show 1 ≤ N by omega)] using h ⟨N-1,by omega⟩
    rintro _ ⟨t,⟨ht,ht'⟩,rfl⟩
    apply (centers_convex c Finset.univ).segment_subset h0 h1
    rw [segment_eq_image]
    refine ⟨t/R,⟨div_nonneg ht hR.le,(div_le_one hR).mpr ht'⟩,?_⟩
    simp [smul_smul,div_mul_cancel₀ _ hR.ne']

lemma rod_slice {R t r : ℝ} (hr : r ∈ Icc 0 R)
    (hm : ∀ u ∈ Icc 0 R, (t-r)^2 ≤ (t-u)^2) :
    area L 0 (body (rod L R)) t = area L 0 (disk d) (t-r) := by
  unfold area
  congr 1
  ext y
  rw [mem_round]
  change 0 + t • axis L + flat L y ∈ rod L R + disk d ↔ _
  rw [zero_add, Set.mem_add]
  constructor
  · rintro ⟨_,⟨u,hu,rfl⟩,z,hz,he⟩
    have hz' : z = (t-u) • axis L + flat L y := by
      rw [← add_left_cancel_iff (a := u • axis L),he]
      module
    rw [hz',disk,mem_closedBall,dist_zero_right,← sq_le_sq₀ (norm_nonneg _) zero_le_one,
      pyth,one_pow] at hz
    linarith [hm u hu]
  · intro h
    refine ⟨r • axis L,⟨r,hr,rfl⟩,(t-r) • axis L + flat L y, ?_, by module⟩
    rwa [disk,mem_closedBall,dist_zero_right,← sq_le_sq₀ (norm_nonneg _) zero_le_one,
      pyth,one_pow]

lemma rod_volume {R : ℝ} (hR : 0 ≤ R) :
    volume.real (body (rod L R)) = kappa d + R*kappa (d-1) := by
  let f := area L 0 (body (rod L R))
  let g := area L 0 (disk d)
  have hf := slice_volume L 0 (body_compact (show IsCompact (rod L R) from
    isCompact_Icc.image (continuous_id.smul continuous_const)))
  have hg := slice_volume L 0 (disk_compact d)
  have left (t : ℝ) (ht : t ≤ 0) : f t = g t := by
    simpa [f,g] using rod_slice L (t := t) (left_mem_Icc.mpr hR)
      (fun u hu => by nlinarith [hu.1])
  have right (t : ℝ) (ht : R ≤ t) : f t = g (t-R) :=
    rod_slice L (right_mem_Icc.mpr hR) (fun u hu => by
      nlinarith [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hu.2),sq_nonneg (R-u)])
  have middle (t : ℝ) (ht : t ∈ Icc 0 R) : f t = kappa (d-1) := by
    have h := rod_slice L (t := t) ht (fun u _ => by simp [sq_nonneg])
    rw [sub_self] at h
    refine h.trans ?_
    have he : slice L 0 (disk d) 0 = disk (d-1) := by
      ext y
      simp [slice,disk]
    rw [area,he,kappa]
  have bound : (∫ t in (-1:ℝ)..R+1, f t) = volume.real (body (rod L R)) := by
    refine (bounded_integral (by linarith : (-1:ℝ) ≤ R+1) ?_).trans hf.2
    intro t ht
    rcases lt_or_ge t (-1) with h|h
    · rw [left t (by linarith)]
      exact round_empty L _ (fun h' => h.not_ge h'.1)
    · have hh : R+1 < t := lt_of_not_ge fun hh => ht ⟨h,hh⟩
      rw [right t (by linarith)]
      exact round_empty L _ (fun h' => by linarith [h'.2])
  have ball : (∫ t in (-1:ℝ)..1, g t) = kappa d :=
    (bounded_integral (by norm_num) (round_empty L)).trans hg.2
  have a : (∫ t in (-1:ℝ)..0, f t) = ∫ t in (-1:ℝ)..0, g t := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 0)]
    exact fun t ht => left t ht.2
  have b : (∫ t in (0:ℝ)..R, f t) = R*kappa (d-1) := by
    rw [intervalIntegral.integral_congr (g := fun _ => kappa (d-1))
      (by rw [uIcc_of_le hR]; exact fun t ht => middle t ht),
      intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  have c : (∫ t in R..R+1, f t) = ∫ t in (0:ℝ)..1, g t := by
    rw [intervalIntegral.integral_congr (g := fun t => g (t-R))
      (by rw [uIcc_of_le (by linarith : R ≤ R+1)]; exact fun t ht => right t ht.1),
      intervalIntegral.integral_comp_sub_right, sub_self,add_sub_cancel_left]
  have adj (u : ℝ → ℝ) (hu : Integrable u) (x y z : ℝ) :
      (∫ t in x..y, u t) + (∫ t in y..z, u t) = ∫ t in x..z, u t :=
    intervalIntegral.integral_add_adjacent_intervals hu.intervalIntegrable hu.intervalIntegrable
  linarith [adj f hf.1 (-1) 0 R, adj f hf.1 (-1) R (R+1), adj g hg.1 (-1) 0 1]

end SeparableBalls
