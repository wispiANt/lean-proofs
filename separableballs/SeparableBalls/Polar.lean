module

public import SeparableBalls.Sections
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Analysis.Convex.Basic

@[expose] public section
noncomputable section
namespace SeparableBalls
open MeasureTheory MeasureTheory.Measure Metric Set Module
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
theorem polar_preserving : MeasurePreserving
    (fun z : sphere (0 : E) 1 × Ioi (0 : ℝ) => z.2.val • z.1.val)
    ((volume : Measure E).toSphere.prod (volumeIoiPow (finrank ℝ E - 1))) volume := by
  have h : MeasurePreserving (homeomorphUnitSphereProd E).toMeasurableEquiv
      ((volume : Measure E).comap (↑))
      ((volume : Measure E).toSphere.prod (volumeIoiPow (finrank ℝ E - 1))) :=
    measurePreserving_homeomorphUnitSphereProd _
  have g := (measurePreserving_subtype_coe (μa := (volume : Measure E))
    (measurableSet_singleton (0 : E)).compl).comp h.symm
  rw [restrict_eq_self_of_ae_mem (by simp [Filter.Eventually, mem_ae_iff])] at g
  exact g

omit [MeasurableSpace E] [BorelSpace E] [Nontrivial E] [FiniteDimensional ℝ E] in
theorem ray_max {K : Set E} (hk : IsCompact K) (h0 : (0:E) ∈ K) {v : E} (hv : ‖v‖ = 1) :
    ∃ a : ℝ, IsGreatest {r : ℝ | r • v ∈ K} a := by
  have hi : Isometry (fun r : ℝ => r • v) := by
    apply Isometry.of_dist_eq
    intro x y
    simp [dist_eq_norm, ← sub_smul, norm_smul, hv]
  exact (hi.isClosedEmbedding.isCompact_preimage hk).exists_isGreatest ⟨0, by simpa⟩

private def mass (K : Set E) (v : sphere (0 : E) 1) :=
  (volumeIoiPow (finrank ℝ E - 1)).real {r | r.val • v.val ∈ K}

private theorem radial_interval (n : ℕ) (a : Ioi (0 : ℝ)) :
    volumeIoiPow n (Iic a) = volumeIoiPow n (Iio a) := by
  have hz : volumeIoiPow n {a} = 0 := by
    apply withDensity_absolutelyContinuous
    rw [(MeasurableEmbedding.subtype_coe measurableSet_Ioi).comap_apply]
    simp
  rw [show Iic a = Iio a ∪ {a} by ext; simp [le_iff_lt_or_eq], measure_union (by simp) (measurableSet_singleton _), hz, add_zero]

omit [MeasurableSpace E] [BorelSpace E] in
private theorem mass_eq {K : Set E} (hc : Convex ℝ K) (h0 : (0:E) ∈ K)
    (v : sphere (0 : E) 1) {a : ℝ} (ha : IsGreatest {r : ℝ | r • v.val ∈ K} a) :
    mass K v = a ^ finrank ℝ E / finrank ℝ E := by
  have hm : 0 < finrank ℝ E := finrank_pos
  have hn : 0 ≤ a := ha.2 (show (0 : ℝ) • v.val ∈ K by simpa)
  unfold mass
  rcases hn.eq_or_lt with rfl | hp
  · have he : {r : Ioi (0 : ℝ) | r.val • v.val ∈ K} = ∅ :=
      eq_empty_of_forall_notMem fun r hr => (not_le_of_gt r.property) (ha.2 hr)
    simp [he, zero_pow hm.ne']
  have he : {r : Ioi (0 : ℝ) | r.val • v.val ∈ K} = Iic (⟨a,hp⟩ : Ioi (0 : ℝ)) := by
    ext r
    refine ⟨fun hr => ha.2 hr, fun (hr : r.val ≤ a) => ?_⟩
    have hx := hc.smul_mem_of_zero_mem h0 (show a • v.val ∈ K from ha.1)
      (show r.val / a ∈ Icc (0 : ℝ) 1 from ⟨div_nonneg r.property.le hp.le, (div_le_one hp).2 hr⟩)
    rwa [smul_smul, div_mul_cancel₀ _ hp.ne'] at hx
  rw [he, measureReal_def, radial_interval, volumeIoiPow_apply_Iio, ← Nat.cast_succ, Nat.succ_eq_add_one,
    Nat.sub_add_cancel hm, ENNReal.toReal_ofReal (by positivity)]

omit [MeasurableSpace E] [BorelSpace E] in
private theorem mass_ball (v : sphere (0 : E) 1) {s : ℝ} (hs : 0 < s) :
    mass (closedBall (0 : E) s) v = s ^ finrank ℝ E / finrank ℝ E := by
  have hv : ‖v.val‖ = 1 := mem_sphere_zero_iff_norm.mp v.property
  apply mass_eq (convex_closedBall _ _) (mem_closedBall_self hs.le)
  constructor
  · simp [mem_closedBall, norm_smul, hv, abs_of_pos hs]
  · intro r hr
    simp [mem_closedBall, norm_smul, hv] at hr
    exact (le_abs_self r).trans hr

private theorem mass_sum {A B : Set E} (hA : IsCompact A) (hB : IsCompact B) (s : ℝ) :
    let μ := (volume : Measure E).toSphere
    let f := fun v => mass A v + mass B v + 2 * mass (closedBall (0 : E) s) v
    Integrable f μ ∧ (∫ v, f v ∂μ) =
      volume.real A + volume.real B + 2 * volume.real (closedBall (0 : E) s) := by
  have section_eq {K : Set E} (hk : IsCompact K) :
      Integrable (mass K) (volume : Measure E).toSphere ∧
      (∫ v, mass K v ∂(volume : Measure E).toSphere) = volume.real K :=
    sections polar_preserving hk
  obtain ⟨ia, ea⟩ := section_eq hA
  obtain ⟨ib, eb⟩ := section_eq hB
  obtain ⟨ic, ec⟩ := section_eq (isCompact_closedBall (0 : E) s)
  refine ⟨(ia.add ib).add (ic.const_mul 2), ?_⟩
  dsimp
  rw [integral_add (f := fun v => mass A v + mass B v) (ia.add ib) (ic.const_mul 2), integral_add ia ib, integral_const_mul,
    ea, eb, ec]

theorem polar : ∀ {A B G H : Set E} {s : ℝ}, 0 < s →
    IsCompact A → IsCompact B → IsCompact G → IsCompact H →
    Convex ℝ A → Convex ℝ B → Convex ℝ G → Convex ℝ H →
    0 ∈ A → 0 ∈ B → 0 ∈ G → 0 ∈ H →
    (∀ v : E, ‖v‖ = 1 → ∀ a b g h : ℝ,
      IsGreatest {r : ℝ | r • v ∈ A} a → IsGreatest {r : ℝ | r • v ∈ B} b →
      IsGreatest {r : ℝ | r • v ∈ G} g → IsGreatest {r : ℝ | r • v ∈ H} h →
      let m := Module.finrank ℝ E
      a^m + b^m + 2 ≤ g^m + h^m + 2*s^m) →
    volume.real A + volume.real B + 2 * volume.real (closedBall (0 : E) 1) ≤
    volume.real G + volume.real H + 2 * volume.real (closedBall (0 : E) s) := by
  intro A B G H s hs kA kB kG kH cA cB cG cH zA zB zG zH h
  obtain ⟨iL, eL⟩ := mass_sum kA kB 1
  obtain ⟨iR, eR⟩ := mass_sum kG kH s
  rw [← eL, ← eR]
  apply integral_mono iL iR
  intro v
  have hv := mem_sphere_zero_iff_norm.mp v.property
  obtain ⟨a, ha⟩ := ray_max kA zA hv
  obtain ⟨b, hb⟩ := ray_max kB zB hv
  obtain ⟨g, hg⟩ := ray_max kG zG hv
  obtain ⟨d, hd⟩ := ray_max kH zH hv
  dsimp
  rw [mass_eq cA zA v ha, mass_eq cB zB v hb, mass_eq cG zG v hg, mass_eq cH zH v hd,
    mass_ball v hs, mass_ball v zero_lt_one, one_pow, ← mul_div_assoc, ← mul_div_assoc,
    mul_one, ← add_div, ← add_div, ← add_div, ← add_div]
  exact div_le_div_of_nonneg_right (h v hv a b g d ha hb hg hd) (Nat.cast_nonneg _)

end SeparableBalls
