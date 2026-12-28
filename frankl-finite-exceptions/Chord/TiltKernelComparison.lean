module

public import Chord.TiltCrossingMGF
public import Chord.TiltStrictPair

@[expose] public section

/-! Compare the auxiliary tilt derivative with the actual centered
moment generating function and its Bernoulli replacement. -/

open MeasureTheory ProbabilityTheory

namespace Chord

theorem crossing_mgf_derivative_comparisons {n : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ y ∂μ, y ∈ Set.Icc (0 : ℝ) 1) {b m p L : ℝ}
    (hm : (∫ y, y ∂μ) = m)
    (hc : ∀ᵐ y ∂μ, iidLowerTail n μ (b-y) = p-L*(y-m)) (s : ℝ) :
    let U := (1-Real.exp (-s))*mgf (crossingCoordinate b m) (crossingMeasure μ (iidSumLaw n μ) b) s
    let W := L*deriv (mgf (fun y => y-m) μ) s
    U ≤ W ∧ (s ≠ 0 → 0 < L → (¬ ∀ᵐ y ∂μ, y = m) →
      (¬ ∀ᵐ y ∂μ, y ∈ ({0,1} : Set ℝ)) → U < W) := by
  let ρ := iidSumLaw n μ
  let P := μ.prod μ
  let A := {p : ℝ × ℝ | p.2 < p.1}
  let F (p : ℝ × ℝ) := (p.1-p.2) *
    (∫ t in Set.Ioc (b-p.1) (b-p.2), Real.exp (s*crossingCoordinate b m (p,t)) ∂ρ)
  let G (p : ℝ × ℝ) := (p.1-p.2)*(Real.exp (s*(p.1-m))-Real.exp (s*(p.2-m)))
  let c := 1-Real.exp (-s)
  have hA : MeasurableSet A := measurableSet_lt measurable_snd measurable_fst
  obtain ⟨hM, hFi⟩ := crossing_mgf_eq_ordered (n := n) μ hμ b m s
  change mgf (crossingCoordinate b m) (crossingMeasure μ ρ b) s = (∫ p in A, F p ∂P) at hM
  have hFi' : IntegrableOn F A P := hFi
  have h₁ : ∀ᵐ q ∂P, q.1 ∈ Set.Icc (0 : ℝ) 1 := Measure.quasiMeasurePreserving_fst.ae hμ
  have h₂ : ∀ᵐ q ∂P, q.2 ∈ Set.Icc (0 : ℝ) 1 := Measure.quasiMeasurePreserving_snd.ae hμ
  have hu : ∀ᵐ q ∂P, iidLowerTail n μ (b-q.1) = p-L*(q.1-m) :=
    Measure.quasiMeasurePreserving_fst.ae hc
  have hv : ∀ᵐ q ∂P, iidLowerTail n μ (b-q.2) = p-L*(q.2-m) :=
    Measure.quasiMeasurePreserving_snd.ae hc
  have hG : Measurable G := by dsimp [G]; fun_prop
  let K := Real.exp (|s| * (1+|m|))
  have hExp (y : ℝ) (hy : y ∈ Set.Icc (0 : ℝ) 1) : Real.exp (s*(y-m)) ≤ K := by
    apply Real.exp_le_exp.mpr
    calc
      s*(y-m) ≤ |s*(y-m)| := le_abs_self _
      _ = |s| * |y-m| := abs_mul _ _
      _ ≤ |s| * (1+|m|) := by
        apply mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) (abs_nonneg _)
        rw [abs_of_nonneg hy.1]
        linarith only [hy.2]
  have hGi : Integrable G P := by
    apply (integrable_const (2*K)).mono hG.aestronglyMeasurable
    filter_upwards [h₁, h₂] with q hq₁ hq₂
    have hΔ : |q.1-q.2| ≤ 1 := abs_le.mpr
      ⟨by linarith only [hq₁.1, hq₂.2], by linarith only [hq₁.2, hq₂.1]⟩
    have h := abs_sub (Real.exp (s*(q.1-m))) (Real.exp (s*(q.2-m)))
    rw [abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)] at h
    have hPos : 0 ≤ K := (Real.exp_pos _).le
    change |G q| ≤ |2*K|
    rw [abs_of_nonneg (show 0 ≤ (2 : ℝ)*K from mul_nonneg (by norm_num) hPos)]
    dsimp [G]
    rw [abs_mul]
    apply (mul_le_of_le_one_left (abs_nonneg _) hΔ).trans
    exact h.trans (by linarith only [hExp q.1 hq₁, hExp q.2 hq₂])
  have hcompare : ∀ᵐ q ∂P.restrict A, c*F q ≤ L*G q ∧
      (s ≠ 0 → q.1-q.2 < 1 → 0 < L → c*F q < L*G q) := by
    filter_upwards [ae_restrict_of_ae h₁ (s := A), ae_restrict_of_ae h₂ (s := A),
      ae_restrict_of_ae hu (s := A), ae_restrict_of_ae hv (s := A),
      ae_restrict_mem (μ := P) hA] with q hq₁ hq₂ hqu hqv hq
    have hlt : q.2 < q.1 := hq
    have hΔ : q.1-q.2 ≤ 1 := by linarith only [hq₁.2, hq₂.1]
    have he := cutoff_interval_mass_of_contact μ hlt.le hqu hqv
    have ht := tilt_crossing_interval_comparisons (ρ := ρ) (s := s) (m := m) hlt hΔ he
    refine ⟨?_, fun hs hΔ' hL => ?_⟩
    · have hmul := mul_le_mul_of_nonneg_left ht.1 (sub_nonneg.mpr hlt.le)
      simpa only [F, G, c, crossingCoordinate, mul_left_comm] using hmul
    · have hmul := mul_lt_mul_of_pos_left (ht.2 hs hΔ' hL) (sub_pos.mpr hlt)
      simpa only [F, G, c, crossingCoordinate, mul_left_comm] using hmul
  have hleft : (∫ q in A, c*F q ∂P) =
      (1-Real.exp (-s))*mgf (crossingCoordinate b m) (crossingMeasure μ ρ b) s := by
    rw [integral_const_mul, hM]
  have hright : (∫ q in A, L*G q ∂P) = L*deriv (mgf (fun y => y-m) μ) s := by
    rw [integral_const_mul, (hasDerivAt_centered_mgf_ordered μ hμ hm s).deriv]
  rw [← hleft, ← hright]
  have hi₁ : IntegrableOn (fun q => c*F q) A P := hFi'.const_mul c
  have hi₂ : IntegrableOn (fun q => L*G q) A P := hGi.integrableOn.const_mul L
  refine ⟨integral_mono_ae hi₁ hi₂ (hcompare.mono fun _ h => h.1), ?_⟩
  intro hs hL hnon hnotBern
  let E := {q : ℝ × ℝ | q.2 < q.1 ∧ q.1-q.2 < 1}
  have hE : MeasurableSet E := by
    exact hA.inter (measurableSet_lt (measurable_fst.sub measurable_snd) measurable_const)
  have hp : 0 < P.restrict A E := by
    have hsub : E ⊆ A := fun _ h => h.1
    rw [Measure.restrict_apply hE, Set.inter_eq_left.mpr hsub]
    exact positive_short_ordered_pair μ hμ hm hnon hnotBern
  apply integral_lt_of_ae_le_of_positive_gap hi₁ hi₂ (hcompare.mono fun _ h => h.1)
  exact hp.trans_le (measure_mono_ae (hcompare.mono fun q h he => h.2 hs (show q.1-q.2 < 1 from (show q.2 < q.1 ∧ q.1-q.2 < 1 from he).2) hL))

theorem crossing_mgf_bernoulli_le {n : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ y ∂μ, y ∈ Set.Icc (0 : ℝ) 1) {b m p L : ℝ}
    (hm : (∫ y, y ∂μ) = m)
    (hc : ∀ᵐ y ∂μ, iidLowerTail n μ (b-y) = p-L*(y-m)) (s : ℝ) :
    (1-Real.exp (-s))*mgf (crossingCoordinate b m) (crossingMeasure μ (iidSumLaw n μ) b) s ≤
      L*(∫ y, (y-m)^2 ∂μ)*(1-Real.exp (-s))*Real.exp (s*(1-m)) := by
  let P := crossingMeasure μ (iidSumLaw n μ) b
  let U := crossingCoordinate b m
  let c := 1-Real.exp (-s)
  have ha : ∀ᵐ q ∂P, U q ∈ Set.Icc (-m) (1-m) := ae_crossingCoordinate_mem μ _ hμ b m
  have hi : Integrable (fun q => Real.exp (s*U q)) P := by
    apply integrable_exp_of_ae_bounded (measurable_crossingCoordinate b m).aemeasurable
      (B := (1+|m|))
    filter_upwards [ha] with q hq
    exact abs_le.mpr ⟨by linarith only [hq.1, le_abs_self m],
      by linarith only [hq.2, neg_abs_le m]⟩
  have h := integral_mono_ae (hi.const_mul c) (integrable_const (c*Real.exp (s*(1-m)))) <| by
    filter_upwards [ha] with q hq using tilt_signed_exp_mono (s := s) hq.2
  change (∫ q, c*Real.exp (s*U q) ∂P) ≤ ∫ _q, c*Real.exp (s*(1-m)) ∂P at h
  rw [integral_const_mul, integral_const, smul_eq_mul,
    crossing_measure_mass μ hμ hm hc] at h
  simpa [mgf, mul_assoc] using h

end Chord
