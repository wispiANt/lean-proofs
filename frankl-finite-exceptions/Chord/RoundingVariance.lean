module

public import Chord.RoundingConditional
public import Chord.RoundingCutoff
public import Chord.RoundingStrictEvent

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped unitInterval ProbabilityTheory

namespace Chord

theorem iid_rounding_comparisons {n k : ℕ} (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (hμ : ∀ᵐ y ∂μ, y ∈ Set.Icc (0 : ℝ) 1)
    {m : I} {b L : ℝ} (hm : (∫ y, y ∂μ) = m)
    (hcontact : ∀ᵐ y ∂μ, iidLowerTail n μ (b-y) =
      iidLowerTail (n+1) μ b - L*(y-(m : ℝ))) :
    let d := n+1
    let x := (d : ℝ) * m
    let V := (d : ℝ) * ∫ y, (y-(m : ℝ))^2 ∂μ
    let V₀ := (d : ℝ) * (m*(1-(m : ℝ)))
    let L₀ := binomialSlope n k m
    let Q := iidLowerTail d μ b - (Bin(ℝ,d,m)).real (Set.Iic (k : ℝ))
    (x-b)*Q ≤ (L-L₀)*V ∧ L*V ≤ L₀*V₀+(x-(k+1))*Q ∧
      (0 < (roundingMeasure d μ) {y | b < unroundedSum y ∧ roundedSum y ≤ k} →
        (x-b)*Q < (L-L₀)*V) := by
  let d := n+1
  let x := (d : ℝ) * m
  let V := (d : ℝ) * ∫ y, (y-(m : ℝ))^2 ∂μ
  let V₀ := (d : ℝ) * (m*(1-(m : ℝ)))
  let L₀ := binomialSlope n k m
  let P := roundingMeasure d μ
  let S := unroundedSum (d := d)
  let R := roundedSum (d := d)
  let A := {y | S y ≤ b}
  let C := {y | R y ≤ (k : ℝ)}
  have hfin : IsFiniteMeasure P := by
    change IsFiniteMeasure (Measure.pi (fun _ : Fin d => roundedTrial μ))
    infer_instance
  have hmS : Measurable S := measurable_unroundedSum d
  have hmR : Measurable R := measurable_roundedSum d
  have hS : Integrable S P := by
    have h₀ : Integrable (fun y : ℝ => y) μ :=
      (integrable_const (1 : ℝ)).mono_nonneg measurable_id.aestronglyMeasurable
        (hμ.mono fun _ h => h.1) (hμ.mono fun _ h => h.2)
    have h₁ : Integrable (Prod.fst : ℝ × I → ℝ) (roundedTrial μ) :=
      (roundedTrial_fst μ).integrable_comp_of_integrable h₀
    change Integrable (fun y : Fin d → ℝ × I => ∑ i, (y i).1)
      (Measure.pi (fun _ : Fin d => roundedTrial μ))
    exact integrable_finsetSum _ fun i _ =>
      (measurePreserving_eval (fun _ : Fin d => roundedTrial μ) i).integrable_comp_of_integrable h₁
  have hR : Integrable R P := by
    apply (integrable_const (d : ℝ)).mono_nonneg hmR.aestronglyMeasurable
    · apply ae_of_all
      intro y
      obtain ⟨j, hj⟩ := roundedSum_discrete y
      change roundedSum y = (j : ℝ) at hj
      change 0 ≤ roundedSum y
      rw [hj]
      positivity
    · apply ae_of_all
      intro y
      change (∑ i : Fin d, roundOne (y i).1 (y i).2) ≤ _
      calc
        _ ≤ ∑ _i : Fin d, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro i _
          rcases roundOne_mem (y i).1 (y i).2 with h | h
          · change roundOne (y i).1 (y i).2 = 0 at h; simp [h]
          · change roundOne (y i).1 (y i).2 = 1 at h; simp [h]
        _ = d := by simp
  have hSA : (∫ y in A, x-S y ∂P) = L*V := by
    change (∫ y in S ⁻¹' Set.Iic b, (fun z : ℝ => x-z) (S y) ∂P) = _
    have hf : Measurable (fun z : ℝ => x-z) := by fun_prop
    rw [← setIntegral_map (f := fun z : ℝ => x-z) measurableSet_Iic
      hf.aestronglyMeasurable hmS.aemeasurable,
      rounding_unrounded_law d μ, iidSumLaw,
      setIntegral_map (f := fun z : ℝ => x-z) measurableSet_Iic
        hf.aestronglyMeasurable (measurable_iidSum d).aemeasurable]
    exact integral_sum_centered_at_quota μ hμ hm hcontact
  have hRA : (∫ y in A, x-R y ∂P) = L*V := by
    exact (roundedSum_centered_at_unrounded_event μ hμ
      {y : Fin d → ℝ | ∑ i, y i ≤ b} (measurableSet_le (measurable_iidSum d) measurable_const) x).trans
      (integral_sum_centered_at_quota μ hμ hm hcontact)
  obtain ⟨hSC, hRC⟩ := rounded_cutoff_centered_moments (k := k) (n := n) μ hμ m hm
  have hSC' : (∫ y in C, x-S y ∂P) = L₀*V := hSC
  have hRC' : (∫ y in C, x-R y ∂P) = L₀*V₀ := hRC
  have h := rounding_comparisons P S R hmS hmR hS hR k rfl
    (ae_of_all _ roundedSum_discrete) hSA hSC' hRA hRC'
  have hA : P.real A = iidLowerTail d μ b := by
    change P.real (S ⁻¹' Set.Iic b) = _
    rw [← map_measureReal_apply hmS measurableSet_Iic, rounding_unrounded_law]
    rfl
  have hC : P.real C = (Bin(ℝ,d,m)).real (Set.Iic (k : ℝ)) := by
    change P.real (R ⁻¹' Set.Iic (k : ℝ)) = _
    rw [← map_measureReal_apply hmR measurableSet_Iic, rounding_rounded_law d μ hμ m hm]
  change (x-b)*(P.real A-P.real C) ≤ (L-L₀)*V ∧ L*V ≤ L₀*V₀+(x-(k+1))*(P.real A-P.real C) at h
  rw [hA, hC] at h
  refine ⟨h.1, h.2, fun he => ?_⟩
  have hs := rounding_comparison_strict P S R hmS hmR hS k hSA hSC' he
  change (x-b)*(P.real A-P.real C) < (L-L₀)*V at hs
  rwa [hA, hC] at hs

theorem iid_rounding_variance_bound {n k : ℕ} (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (hμ : ∀ᵐ y ∂μ, y ∈ Set.Icc (0 : ℝ) 1)
    {m : I} {b f L : ℝ} (hm : (∫ y, y ∂μ) = m)
    (hm₀ : 0 < (m : ℝ)) (hm₁ : (m : ℝ) < 1)
    (hk : k ≤ n) (hb : b = k+f)
    (hcontact : ∀ᵐ y ∂μ, iidLowerTail n μ (b-y) =
      iidLowerTail (n+1) μ b - L*(y-(m : ℝ))) :
    let d := n+1
    let Q := iidLowerTail d μ b - (Bin(ℝ,d,m)).real (Set.Iic (k : ℝ))
    (d : ℝ) * (∫ y, (y-(m : ℝ))^2 ∂μ) ≤
      (d : ℝ) * (m*(1-(m : ℝ))) - (1-f)*Q/binomialSlope n k m := by
  have hc : (0 : ℝ) < n.choose k := Nat.cast_pos.mpr (Nat.choose_pos hk)
  have hs : 0 < binomialSlope n k m :=
    mul_pos (mul_pos hc (pow_pos hm₀ _)) (pow_pos (sub_pos.mpr hm₁) _)
  obtain ⟨h₁, h₂, _⟩ := iid_rounding_comparisons (k := k) μ hμ hm hcontact
  exact rounding_variance_bound hs (show (k : ℝ)+1-b = 1-f by linarith) h₁ h₂

end Chord
