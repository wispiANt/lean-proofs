module

public import JointTest

@[expose] public section

open MeasureTheory Set
noncomputable section
namespace TwoColours
variable {r : ℕ} {C : Clock r} {R : ℝ → ℝ} {z : Prices}
    {dh dy m : ℝ → ℝ} {l p : ℝ}

lemma SmoothClock.mu_pos (s : SmoothClock C dh dy m) {v : ℝ} (hv : v ∈ Ioo (0:ℝ) 1) :
    0 < mu C m v := div_pos (mul_pos (s.pos v hv) (one_div_pos.mpr (C.bpos hv))) hv.1

lemma SmoothClock.mass (s : SmoothClock C dh dy m)
    (hl : 0 < l) (hle : l ≤ p) (hp : p < 1) :
    IntegrableOn (mu C m) (Icc l p) ∧ (∫ v in Icc l p, mu C m v) = C.β l-C.β p := by
  have hs : Icc l p ⊆ Ioo (0:ℝ) 1 := fun _ hv => ⟨hl.trans_le hv.1,hv.2.trans_lt hp⟩
  have hc : ContinuousOn (fun b => -C.β b) (Icc l p) :=
    (continuousOn_const.div (C.bc.mono (hs.trans Ioo_subset_Ico_self))
      (fun _ hv => (C.bpos (hs hv)).ne')).neg
  have hd (v) (hv : v ∈ Ioo l p) :
      HasDerivWithinAt (fun b => -C.β b) (mu C m v) (Ioi v) v :=
    s.beta v (hs (Ioo_subset_Icc_self hv))
  have hi : IntegrableOn (mu C m) (Icc l p) := by
    rw [IntegrableOn,← restrict_Ioc_eq_restrict_Icc]
    exact intervalIntegral.integrableOn_deriv_right_of_nonneg hc hd
      (fun _ hv => (s.mu_pos (hs (Ioo_subset_Icc_self hv))).le)
  refine ⟨hi,?_⟩
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hle,
    intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hle hc hd
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hle).mpr hi)]
  ring

lemma Shape.kernel_int (h : Shape C R z) (s : SmoothClock C dh dy m)
    {j a : ℕ} (hj : j < r-1) (ha : a ≤ j+1)
    (hl : 0 < l) (hp : p ∈ Ioo (0:ℝ) 1) :
    IntegrableOn (fun v => scaleB C m a v * kernel C R z dh dy j p v * mu C m v)
      (Icc l p) := by
  have hs : Icc l p ⊆ Ioo (0:ℝ) 1 := fun _ hv => ⟨hl.trans_le hv.1,hv.2.trans_lt hp.2⟩
  have hd : Clock.Density (startCost C R z j) l p
      (fun v => slope C R z j p v (dh v) (dy v)) :=
    (h.reg j hj).density hp hl.le fun v hv =>
      let hv' := hs (Ioo_subset_Icc_self hv)
      start_deriv C R z j hj p hv' (s.h _ hv') (s.y _ hv')
  have hc : ContinuousOn (fun v => 2^r * C.h v^(r-1-a)) (Icc l p) :=
    continuousOn_const.mul ((C.hc.mono (hs.trans Ioo_subset_Icc_self)).pow _)
  refine Integrable.congr (IntegrableOn.continuousOn_mul hc hd.int isCompact_Icc) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
  have hv' := hs hv
  rw [slope_eq C R z dh dy hj hp hv',mul_right_comm (scaleB _ _ _ _) _ _,
    scale_eq C hv' (s.pos v hv') a (by omega) (by omega)]
  simp only [mul_assoc]

theorem Shape.pointwise (h : Shape C R z) (s : SmoothClock C dh dy m)
    {j a : ℕ} (hj : j < r-1) (ha : a ≤ j+1)
    (hl : 0 < l) (hle : l ≤ p) (hp : p < 1) {A D : ℝ} (hn : 0 ≤ D)
    (hb : ∀ v ∈ Ioo l p, A * (scaleB C m a v * kernel C R z dh dy j p v) ≤ D) :
    A * averageCost C R z dh dy m a j l p ≤ D := by
  rcases hle.eq_or_lt with he|ht
  · simp [averageCost,he,hn]
  have hp' : p ∈ Ioo (0:ℝ) 1 := ⟨hl.trans ht,hp⟩
  have hd := sub_pos.mpr (C.decreasing ⟨hl,ht.trans hp⟩ hp' ht)
  obtain ⟨hi,he⟩ := s.mass hl ht.le hp
  rw [averageCost,← mul_div_assoc,div_le_iff₀ hd,← he,← integral_const_mul,← integral_const_mul]
  refine integral_mono_ae ((h.kernel_int s hj ha hl hp').const_mul A) (hi.const_mul D) ?_
  rw [← restrict_Ioo_eq_restrict_Icc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
  exact (mul_assoc _ _ _).ge.trans (mul_le_mul_of_nonneg_right (hb v hv)
    (s.mu_pos ⟨hl.trans hv.1,hv.2.trans hp⟩).le)

end TwoColours
