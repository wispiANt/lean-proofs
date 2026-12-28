module

public import Chord.TiltIID

@[expose] public section

/-! Symmetrize the derivative of the tilted iid cutoff probability
as an integral over the crossing interval. -/

open MeasureTheory ProbabilityTheory

namespace Chord

theorem iid_mgf_power (d : ℕ) (μ : Measure ℝ) [IsProbabilityMeasure μ] (s : ℝ) :
    mgf (fun y : Fin d → ℝ => ∑ j, y j) (Measure.pi (fun _ : Fin d => μ)) s =
      mgf id μ s ^ d := by
  simp only [mgf, id_eq, Finset.mul_sum, Real.exp_sum]
  simpa only [Fintype.card_fin] using
    (integral_fintype_prod_eq_pow (ι := Fin d) (μ := μ) (fun z => Real.exp (s*z)))

theorem hasDerivAt_iid_tilt {n : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ y ∂μ, y ∈ Set.Icc (0 : ℝ) 1) (s b : ℝ) :
    let d := n+1
    let P := Measure.pi (fun _ : Fin d => μ)
    let S (y : Fin d → ℝ) := ∑ j, y j
    let A := {y | S y ≤ b}
    let crossing := ∫ p in {p : ℝ × ℝ | p.2 < p.1},
      (p.1-p.2)*Real.exp (s*(p.1+p.2)) *
        (∫ t in Set.Ioc (b-p.1) (b-p.2), Real.exp (s*t) ∂iidSumLaw n μ)
      ∂μ.prod μ
    HasDerivAt (tiltedProbability P S A) (-((d : ℝ)*crossing) / mgf id μ s^(d+1)) s := by
  let d := n+1
  let P := Measure.pi (fun _ : Fin d => μ)
  let S (y : Fin d → ℝ) := ∑ j, y j
  let A := {y | S y ≤ b}
  let F (z : ℝ) := Real.exp (s*z)
  let ρ := iidSumLaw n μ
  let G (z : ℝ) := F z*expCutoff ρ s (b-z)
  let m := mgf id μ s
  let m' := ∫ z, z*F z ∂μ
  let N := ∫ z, G z ∂μ
  let N' := ∫ z, z*G z ∂μ
  let D : ℝ := d
  have hFi : Integrable F μ := integrable_exp_of_ae_bounded measurable_id.aemeasurable
    (hμ.mono fun z hz => by simpa [abs_of_nonneg hz.1] using hz.2) s
  have hzF₀ : 0 ≤ᵐ[μ] fun z => z*F z := hμ.mono fun z hz => mul_nonneg hz.1 (Real.exp_pos _).le
  have hF_meas : Measurable F := by dsimp [F]; fun_prop
  have hzF : Integrable (fun z => z*F z) μ := hFi.mono_nonneg
    (measurable_id.mul hF_meas).aestronglyMeasurable hzF₀
    (hμ.mono fun _ hz => mul_le_of_le_one_left (Real.exp_pos _).le hz.2)
  have hFr : Integrable F ρ := integrable_exp_of_ae_bounded measurable_id.aemeasurable
    ((iidSumLaw_ae_mem μ hμ).mono fun z hz => by simpa [abs_of_nonneg hz.1] using hz.2) s
  have hGi : Integrable G μ :=
    integrable_exp_cutoff_weight μ ρ s b hFi (ae_of_all _ fun _ => (Real.exp_pos _).le) hFr
  have hzGi : Integrable (fun z => z*G z) μ := by
    simpa only [G, mul_assoc] using integrable_exp_cutoff_weight μ ρ s b hzF hzF₀ hFr
  have hm : 0 < m := mgf_pos hFi
  have hsup : ∀ᵐ y ∂P, |S y| ≤ D :=
    (iidSum_ae_mem μ hμ).mono fun y hy => by
      change |∑ j : Fin d, y j| ≤ (d : ℝ)
      rw [abs_of_nonneg hy.1]
      exact hy.2
  have hsup₁ : ∀ᵐ z ∂μ, |id z| ≤ (1 : ℝ) :=
    hμ.mono fun z hz => by simpa [abs_of_nonneg hz.1] using hz.2
  have hS : AEMeasurable S P := (measurable_iidSum d).aemeasurable
  have hTilt := hasDerivAt_tiltedProbability hS hsup A s
  have hd : (∫ y, S y*Real.exp (s*S y) ∂P) = D*m^(d-1)*m' := by
    have h₁ := hasDerivAt_mgf_of_ae_bounded hS hsup s
    have h₂ := (hasDerivAt_mgf_of_ae_bounded (P := μ) measurable_id.aemeasurable hsup₁ s).pow d
    have he : mgf S P = (fun t => mgf id μ t ^ d) := funext (iid_mgf_power d μ)
    rw [he] at h₁
    exact h₁.unique h₂
  have hD : mgf S P s = m^d := iid_mgf_power d μ s
  obtain ⟨hN, hN'⟩ := iid_tilt_cutoff_moments (n := n) μ hμ s b
  change mgf S (P.restrict A) s = N at hN
  change (∫ y in A, S y*Real.exp (s*S y) ∂P) = D*N' at hN'
  have hcoef : D*N'/m^d - (N/m^d)*(D*m^(d-1)*m'/m^d) =
      -(D*(m'*N-m*N'))/m^(d+1) := by
    have hpow : m^d = m^(d-1)*m := by
      nth_rw 1 [show d = (d-1)+1 by simp [d], pow_succ]
    have hpow' : m^(d+1) = m^d*m := pow_succ _ _
    rw [hpow', hpow]
    field_simp
    ring
  rw [hN', hd, tiltedProbability, hN, hD, hcoef] at hTilt
  have hcov := integral_ordered_pair_covariance μ F G hFi hGi hzF hzGi
  change m'*N-m*N' = _ at hcov
  have heq :
      (∫ p in {p : ℝ × ℝ | p.2 < p.1},
        (p.1-p.2)*(F p.1*G p.2 - G p.1*F p.2) ∂μ.prod μ) =
      ∫ p in {p : ℝ × ℝ | p.2 < p.1},
        (p.1-p.2)*Real.exp (s*(p.1+p.2)) *
          (∫ t in Set.Ioc (b-p.1) (b-p.2), Real.exp (s*t) ∂ρ) ∂μ.prod μ := by
    apply setIntegral_congr_fun (measurableSet_lt measurable_snd measurable_fst)
    intro p hp
    have hDiff := integral_tilted_cutoff_difference (q := b) (u := p.1) (v := p.2)
      (show p.2 < p.1 from hp) hFr
    simp only [G, expCutoff]
    rw [mul_add, Real.exp_add, ← hDiff]
    dsimp [F]
    ring
  rw [hcov, heq] at hTilt
  exact hTilt

end Chord
