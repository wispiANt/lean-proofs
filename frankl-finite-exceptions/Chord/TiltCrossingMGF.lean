module

public import Chord.TiltCrossingMeasure
public import Chord.TiltCrossingBound
public import Chord.TiltOrderedMoment

@[expose] public section

/-! The crossing measure has mass equal to the supporting slope times the
variance. Its moment generating function is the normalized crossing integral. -/

open MeasureTheory ProbabilityTheory

namespace Chord

theorem crossing_mgf_eq_ordered {n : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ y ∂μ, y ∈ Set.Icc (0 : ℝ) 1) (b m s : ℝ) :
    let ρ := iidSumLaw n μ
    let f (p : ℝ × ℝ) := (p.1-p.2) *
      (∫ t in Set.Ioc (b-p.1) (b-p.2), Real.exp (s*crossingCoordinate b m (p,t)) ∂ρ)
    mgf (crossingCoordinate b m) (crossingMeasure μ ρ b) s =
      (∫ p in {p : ℝ × ℝ | p.2 < p.1}, f p ∂μ.prod μ) ∧
        IntegrableOn f {p : ℝ × ℝ | p.2 < p.1} (μ.prod μ) := by
  let ρ := iidSumLaw n μ
  let P := (μ.prod μ).prod ρ
  let E := crossingSet b
  let U := crossingCoordinate b m
  let F (q : CrossingTriple) := Real.exp (s*U q)
  have hE := measurableSet_crossingSet b
  have hF : Measurable F := Real.measurable_exp.comp ((measurable_crossingCoordinate b m).const_mul s)
  have hQ : ∀ᵐ q ∂P.restrict E, U q ∈ Set.Icc (-m) (1-m) :=
    ae_restrict_crossingCoordinate_mem μ ρ hμ b m
  have hFi : IntegrableOn F E P := by
    apply integrable_exp_of_ae_bounded (measurable_crossingCoordinate b m).aemeasurable
      (B := 1+|m|)
    filter_upwards [hQ] with q hq
    refine abs_le.mpr ⟨?_, ?_⟩
    · linarith only [hq.1, le_abs_self m]
    · linarith only [hq.2, neg_abs_le m]
  have hΔ : ∀ᵐ q ∂P.restrict E, q.1.1-q.1.2 ∈ Set.Icc (0 : ℝ) 1 := by
    filter_upwards [ae_restrict_crossing_pair_mem μ ρ hμ b,
      ae_restrict_mem (μ := P) hE] with q hq12 hq
    obtain ⟨hq₁,hq₂⟩ := hq12
    exact ⟨sub_nonneg.mpr hq.1.le, by linarith only [hq₁.2, hq₂.1]⟩
  have hΔm : Measurable (fun q : CrossingTriple => q.1.1-q.1.2) := by fun_prop
  have hFi' : IntegrableOn (fun q => (q.1.1-q.1.2)*F q) E P := hFi.mono_nonneg
    (hΔm.mul hF).aestronglyMeasurable
    (hΔ.mono fun _ h => mul_nonneg h.1 (Real.exp_pos _).le)
    (hΔ.mono fun _ h => mul_le_of_le_one_left (Real.exp_pos _).le h.2)
  exact integral_crossingMeasure μ ρ hμ b F hFi'

theorem crossing_mgf_eq_tilt_integral {n : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ y ∂μ, y ∈ Set.Icc (0 : ℝ) 1) (b m s : ℝ) :
    mgf (crossingCoordinate b m) (crossingMeasure μ (iidSumLaw n μ) b) s =
      Real.exp (s*(-b-m)) *
      (∫ p in {p : ℝ × ℝ | p.2 < p.1},
        (p.1-p.2)*Real.exp (s*(p.1+p.2)) *
          (∫ t in Set.Ioc (b-p.1) (b-p.2), Real.exp (s*t) ∂iidSumLaw n μ) ∂μ.prod μ) := by
  let F (q : CrossingTriple) := Real.exp (s*crossingCoordinate b m q)
  rw [(crossing_mgf_eq_ordered (n := n) μ hμ b m s).1, ← integral_const_mul]
  apply integral_congr_ae
  apply ae_of_all
  intro p
  have hfactor (t : ℝ) : F (p,t) =
      (Real.exp (s*(-b-m))*Real.exp (s*(p.1+p.2)))*Real.exp (s*t) := by
    dsimp [F, crossingCoordinate]
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  change (p.1-p.2)*(∫ t in Set.Ioc (b-p.1) (b-p.2), F (p,t) ∂iidSumLaw n μ) = _
  simp_rw [hfactor, integral_const_mul]
  ring

theorem crossing_measure_mass {n : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ y ∂μ, y ∈ Set.Icc (0 : ℝ) 1) {b m p L : ℝ}
    (hm : (∫ y, y ∂μ) = m)
    (hc : ∀ᵐ y ∂μ, iidLowerTail n μ (b-y) = p-L*(y-m)) :
    (crossingMeasure μ (iidSumLaw n μ) b).real Set.univ = L*(∫ y, (y-m)^2 ∂μ) := by
  let A := {q : ℝ × ℝ | q.2 < q.1}
  have hA : MeasurableSet A := measurableSet_lt measurable_snd measurable_fst
  have h := crossing_mgf_eq_tilt_integral (n := n) μ hμ b m 0
  simp only [mgf_zero', zero_mul, Real.exp_zero, mul_one, one_mul, setIntegral_const,
    smul_eq_mul] at h
  rw [h]
  have hu : ∀ᵐ q ∂μ.prod μ, iidLowerTail n μ (b-q.1) = p-L*(q.1-m) :=
    Measure.quasiMeasurePreserving_fst.ae hc
  have hv : ∀ᵐ q ∂μ.prod μ, iidLowerTail n μ (b-q.2) = p-L*(q.2-m) :=
    Measure.quasiMeasurePreserving_snd.ae hc
  have he : (∫ q in A, (q.1-q.2)*(iidSumLaw n μ).real (Set.Ioc (b-q.1) (b-q.2)) ∂μ.prod μ) =
      ∫ q in A, L*(q.1-q.2)^2 ∂μ.prod μ := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae hu (s := A), ae_restrict_of_ae hv (s := A),
      ae_restrict_mem (μ := μ.prod μ) hA] with q hqu hqv hqa
    rw [cutoff_interval_mass_of_contact μ (show q.2 < q.1 from hqa).le hqu hqv]
    ring
  change (∫ q in A, _ ∂μ.prod μ) = _
  rw [he, integral_const_mul, integral_ordered_sq_eq_variance μ hμ hm]

end Chord
