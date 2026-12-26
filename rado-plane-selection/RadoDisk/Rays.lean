module

public import RadoDisk.Slice
public import Mathlib.Analysis.Complex.Isometry
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Extract three well-separated points by rotating a single polar slice. -/
public section
noncomputable section
namespace DiskSelection
open MeasureTheory Real Metric Set

private def turned (S : Set ℂ) (w : Circle) := (rotation w) ⁻¹' S

private theorem turned_area {S : Set ℂ} (hc : IsCompact S) (hb : ∀ z ∈ S, ‖z‖ ≤ 3)
    (w : Circle) :
    IntegrableOn (slice (turned S w)) (Ioo (-π) π) ∧
    (∫ t in Ioo (-π) π, slice (turned S w) t) = volume.real S := by
  have h : ∀ z ∈ turned S w, ‖z‖ ≤ 3 := by
    intro z hz
    simpa only [LinearIsometryEquiv.norm_map] using hb (rotation w z) hz
  obtain ⟨hi,he⟩ := polar_area (hc.measurableSet.preimage (rotation w).continuous.measurable) h
  exact ⟨hi, he.trans ((rotation w).measurePreserving.measureReal_preimage
    hc.measurableSet.nullMeasurableSet)⟩

private theorem good_angle {S : Set ℂ} (hc : IsCompact S) (hb : ∀ z ∈ S, ‖z‖ ≤ 3)
    (ha : 39/5*π < volume.real S) (a b c : Circle) :
    ∃ t, 3*(39/5)/2 < slice (turned S a) t + slice (turned S b) t + slice (turned S c) t := by
  obtain ⟨ia,ea⟩ := turned_area hc hb a
  obtain ⟨ib,eb⟩ := turned_area hc hb b
  obtain ⟨ic,ec⟩ := turned_area hc hb c
  by_contra! h
  have hint := setIntegral_mono_on ((ia.add ib).add ic)
    (integrableOn_const (C := (3*(39/5)/2 : ℝ))) measurableSet_Ioo (fun t _ => h t)
  rw [integral_add' (ia.add ib) ic, integral_add' ia ib, ea, eb, ec, setIntegral_const,
    Real.volume_real_Ioo, max_eq_left (by linarith [pi_pos]), smul_eq_mul] at hint
  linarith

private def plus : Circle := ⟨⟨-1/2, √3/2⟩, by
  change Complex.mk (-1/2) (√3/2) ∈ sphere (0:ℂ) 1
  rw [mem_sphere_zero_iff_norm]
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have e : ‖Complex.mk (-1/2) (√3/2)‖^2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    dsimp
    nlinarith
  nlinarith [norm_nonneg (Complex.mk (-1/2) (√3/2))]⟩

private def minus : Circle := ⟨⟨-1/2, -√3/2⟩, by
  change Complex.mk (-1/2) (-√3/2) ∈ sphere (0:ℂ) 1
  rw [mem_sphere_zero_iff_norm]
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have e : ‖Complex.mk (-1/2) (-√3/2)‖^2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    dsimp
    nlinarith
  nlinarith [norm_nonneg (Complex.mk (-1/2) (-√3/2))]⟩

private def pt (w : Circle) (t r : ℝ) := rotation w (Complex.polarCoord.symm (r,t))

private theorem pt_norm (w : Circle) (t : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    ‖pt w t r‖ = r := by
  simp [pt, abs_of_nonneg hr]

private theorem pt_dist (w v : Circle) (t r s : ℝ) :
    dist (pt w t r) (pt v t s) ^ 2 =
      Complex.normSq ((w : ℂ) * r - (v : ℂ) * s) := by
  have h : ‖(Real.cos t : ℂ) + Real.sin t * Complex.I‖ = 1 := by
    simp
  simp only [pt, rotation_apply, Complex.polarCoord_symm_apply, dist_eq_norm]
  rw [← mul_assoc, ← mul_assoc, ← sub_mul, norm_mul, h, mul_one, Complex.sq_norm]

private theorem dist_far {a b : ℝ} {x y : ℂ}
    (ha : 13/10+1 < a) (hb : 13/10+1 < b)
    (ha' : 27/5 < a^2) (hb' : 27/5 < b^2)
    (h : dist x y ^ 2 = a^2 + b^2 + a*b) : 4 < dist x y := by
  have hab : 27/5 < a*b := by
    rcases le_total a b with h' | h'
    · nlinarith
    · nlinarith
  nlinarith [dist_nonneg (x := x) (y := y)]

private theorem radii_max {S : Set ℂ} (hc : IsCompact S) (h0 : 0 ∈ S)
    (hb : ∀ z ∈ S, ‖z‖ ≤ 3) (t : ℝ) (w : Circle) :
    ∃ r : ℝ, 0 ≤ r ∧ r ≤ 3 ∧ pt w t r ∈ S ∧
      ∀ u : ℝ, 0 < u → Complex.polarCoord.symm (u,t) ∈ turned S w → 0 < u ∧ u ≤ r := by
  have hcont : Continuous (pt w t) := by
    unfold pt
    simp_rw [rotation_apply, Complex.polarCoord_symm_apply]
    fun_prop
  have hs := (isCompact_Icc (a := (0:ℝ)) (b := 3)).inter_right (hc.isClosed.preimage hcont)
  have hz : (0:ℝ) ∈ Icc (0:ℝ) 3 ∩ pt w t ⁻¹' S := by
    refine ⟨⟨le_rfl, by norm_num⟩, ?_⟩
    simpa [pt, Complex.polarCoord_symm_apply] using h0
  obtain ⟨r, ⟨⟨hr,h3⟩,hm⟩,hmx⟩ := hs.exists_isMaxOn ⟨0,hz⟩ continuous_id.continuousOn
  refine ⟨r, hr, h3, hm, fun u hu hu' => ⟨hu, ?_⟩⟩
  have hub := hb (pt w t u) hu'
  rw [pt_norm _ _ hu.le] at hub
  exact hmx (a := u) ⟨⟨hu.le, hub⟩, hu'⟩

private theorem dist_one_plus (r s t : ℝ) :
    dist (pt 1 t r) (pt plus t s) ^ 2 = r^2+s^2+r*s := by
  rw [pt_dist, Complex.normSq_apply]
  simp [plus]
  linear_combination (s^2/4) * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)

private theorem dist_one_minus (r s t : ℝ) :
    dist (pt 1 t r) (pt minus t s) ^ 2 = r^2+s^2+r*s := by
  rw [pt_dist, Complex.normSq_apply]
  simp [minus]
  linear_combination (s^2/4) * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)

private theorem dist_plus_minus (r s t : ℝ) :
    dist (pt plus t r) (pt minus t s) ^ 2 = r^2+s^2+r*s := by
  rw [pt_dist, Complex.normSq_apply]
  simp [plus, minus]
  linear_combination ((r+s)^2/4) * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)

private theorem endpoint {S : Set ℂ} (hc : IsCompact S) (h0 : 0 ∈ S)
    (hb : ∀ z ∈ S, ‖z‖ ≤ 3) (t : ℝ) (w : Circle) :
    ∃ r : ℝ, 0 ≤ r ∧ r^2 ≤ 9 ∧ pt w t r ∈ S ∧ slice (turned S w) t ≤ r^2/2 := by
  obtain ⟨r, hr, h3, hm, hmx⟩ := radii_max hc h0 hb t w
  have hm' : MeasurableSet (turned S w) :=
    hc.measurableSet.preimage (rotation w).continuous.measurable
  refine ⟨r, hr, by nlinarith, hm, ?_⟩
  simpa using slice_bound (t := t) hm' le_rfl hr hmx

/-- A large compact neighborhood yields three separated witnesses.
We maximize along only three individual rays after the averaging step. -/
theorem three_points {S : Set ℂ} (hc : IsCompact S) (h0 : 0 ∈ S)
    (hb : ∀ z ∈ S, ‖z‖ ≤ 3) (ha : 39/5*π < volume.real S) :
    ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, 4 < dist x y ∧ 4 < dist x z ∧ 4 < dist y z ∧
      13/10+1 < ‖x‖ ∧ 13/10+1 < ‖y‖ ∧ 13/10+1 < ‖z‖ ∧
      3*(39/5) < ‖x‖^2 + ‖y‖^2 + ‖z‖^2 := by
  obtain ⟨t,ht⟩ := good_angle hc hb ha 1 plus minus
  obtain ⟨a,ha₀,ha₉,hx,hsa⟩ := endpoint hc h0 hb t 1
  obtain ⟨b,hb₀,hb₉,hy,hsb⟩ := endpoint hc h0 hb t plus
  obtain ⟨c,hc₀,hc₉,hz,hsc⟩ := endpoint hc h0 hb t minus
  have hsum : 3*(39/5) < a^2 + b^2 + c^2 := by linarith only [ht,hsa,hsb,hsc]
  have ax : 27/5 < a^2 := by linarith only [hsum,hb₉,hc₉]
  have bx : 27/5 < b^2 := by linarith only [hsum,ha₉,hc₉]
  have cx : 27/5 < c^2 := by linarith only [hsum,ha₉,hb₉]
  have aa : 13/10+1 < a := by nlinarith only [ax,ha₀]
  have bb : 13/10+1 < b := by nlinarith only [bx,hb₀]
  have cc : 13/10+1 < c := by nlinarith only [cx,hc₀]
  refine ⟨_, hx, _, hy, _, hz, dist_far aa bb ax bx (dist_one_plus a b t),
    dist_far aa cc ax cx (dist_one_minus a c t), dist_far bb cc bx cx (dist_plus_minus b c t), ?_⟩
  rw [pt_norm _ _ ha₀, pt_norm _ _ hb₀, pt_norm _ _ hc₀]
  exact ⟨aa, bb, cc, hsum⟩

end DiskSelection
