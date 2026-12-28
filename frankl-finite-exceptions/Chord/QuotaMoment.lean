module

public import Chord.CenteredMoment

@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace Chord

private theorem integral_coordinate_at_quota {n : ℕ} (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (b : ℝ) (i : Fin (n + 1)) (f : ℝ → ℝ)
    (hf : Integrable f μ) :
    (∫ y in {y : Fin (n + 1) → ℝ | ∑ j, y j ≤ b}, f (y i)
      ∂Measure.pi (fun _ : Fin (n + 1) => μ)) =
      ∫ z, f z * iidLowerTail n μ (b - z) ∂μ := by
  let A := {y : Fin (n + 1) → ℝ | ∑ j, y j ≤ b}
  let B := {p : ℝ × (Fin n → ℝ) | p.1 + ∑ j, p.2 j ≤ b}
  have hA : MeasurableSet A := measurableSet_le (measurable_iidSum _) measurable_const
  have hB : MeasurableSet B := by
    apply measurableSet_le _ measurable_const
    fun_prop
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i
  let g := B.indicator (fun p => f p.1)
  have he : MeasurePreserving e (Measure.pi (fun _ : Fin (n + 1) => μ))
      (μ.prod (Measure.pi (fun _ : Fin n => μ))) :=
    measurePreserving_piFinSuccAbove _ i
  have hpre (y : Fin (n + 1) → ℝ) : e y ∈ B ↔ y ∈ A := by
    change _ + ∑ j : Fin n, y (i.succAbove j) ≤ b ↔ _
    exact (congrArg (· ≤ b) (Fin.sum_univ_succAbove y i).symm).to_iff
  have hcomp : A.indicator (fun y => f (y i)) = g ∘ e := by
    funext y
    change A.indicator (fun y => f (y i)) y = B.indicator (fun q => f q.1) (e y)
    by_cases h : y ∈ A
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem ((hpre y).2 h)]
      rfl
    · rw [Set.indicator_of_notMem h,
        Set.indicator_of_notMem ((hpre y).not.mpr h)]
  change (∫ y in A, f (y i) ∂Measure.pi (fun _ : Fin (n + 1) => μ)) = _
  rw [← integral_indicator hA, hcomp]
  change (∫ y, g (e y) ∂Measure.pi (fun _ : Fin (n+1) => μ)) = _
  rw [he.integral_comp' g, integral_prod g
    ((hf.comp_fst (Measure.pi (fun _ : Fin n => μ))).indicator hB)]
  apply integral_congr_ae
  apply ae_of_all
  intro z
  let C := {y : Fin n → ℝ | ∑ j, y j ≤ b - z}
  have hC : MeasurableSet C := measurableSet_le (measurable_iidSum _) measurable_const
  have hg (y : Fin n → ℝ) : g (z,y) = C.indicator (fun _ => f z) y := by
    change B.indicator (fun q => f q.1) (z,y) = _
    have hc : (z,y) ∈ B ↔ y ∈ C := by
      change z + (∑ j, y j) ≤ b ↔ (∑ j, y j) ≤ b - z
      rw [le_sub_iff_add_le, add_comm z]
    by_cases h : y ∈ C
    · rw [Set.indicator_of_mem (hc.mpr h), Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem (hc.not.mpr h), Set.indicator_of_notMem h]
  change (∫ y, g (z,y) ∂Measure.pi (fun _ : Fin n => μ)) = _
  simp_rw [hg]
  rw [integral_indicator_const (f z) hC, iidLowerTail_eq, smul_eq_mul, mul_comm]

theorem integral_sum_centered_at_quota {n : ℕ} (μ : Measure ℝ)
    [IsProbabilityMeasure μ] {b m L : ℝ}
    (hμ : ∀ᵐ z ∂μ, z ∈ Set.Icc (0 : ℝ) 1)
    (hm : (∫ z, z ∂μ) = m)
    (hcontact : ∀ᵐ z ∂μ, iidLowerTail n μ (b-z) =
      iidLowerTail (n+1) μ b - L * (z-m)) :
    (∫ y in {y : Fin (n+1) → ℝ | ∑ j, y j ≤ b},
      ((n+1 : ℕ) : ℝ) * m - ∑ j, y j ∂Measure.pi (fun _ : Fin (n+1) => μ)) =
      L * (((n+1 : ℕ) : ℝ) * ∫ z, (z-m)^2 ∂μ) := by
  let P := Measure.pi (fun _ : Fin (n+1) => μ)
  let A := {y : Fin (n+1) → ℝ | ∑ j, y j ≤ b}
  have hz : Integrable (fun z : ℝ => z) μ :=
    (integrable_const (1 : ℝ)).mono_nonneg measurable_id.aestronglyMeasurable
      (hμ.mono fun _ h => h.1) (hμ.mono fun _ h => h.2)
  have hf : Integrable (fun z : ℝ => m-z) μ := (integrable_const m).sub hz
  have hcoord (j : Fin (n+1)) : IntegrableOn (fun y => m-y j) A P :=
    by
    apply Integrable.integrableOn
    exact (measurePreserving_eval (fun _ : Fin (n+1) => μ) j).integrable_comp_of_integrable hf
  have hsum (y : Fin (n+1) → ℝ) :
      ((n+1 : ℕ) : ℝ) * m - ∑ j, y j = ∑ j, (m-y j) := by
    rw [Finset.sum_sub_distrib]
    simp
  change (∫ y in A, _ ∂P) = _
  simp_rw [hsum]
  rw [integral_finsetSum _ (fun j _ => hcoord j)]
  simp_rw [show ∀ j : Fin (n+1), (∫ y in A, m-y j ∂P) =
      ∫ z, (m-z)*iidLowerTail n μ (b-z) ∂μ from fun j =>
      integral_coordinate_at_quota μ b j (fun z => m-z) hf]
  rw [integral_centered_contact μ hμ hm hcontact]
  simp [mul_left_comm]

theorem quota_centered_moment_lb {n : ℕ} (μ : Measure ℝ)
    [IsProbabilityMeasure μ] {b m L : ℝ}
    (hμ : ∀ᵐ z ∂μ, z ∈ Set.Icc (0 : ℝ) 1)
    (hm : (∫ z, z ∂μ) = m)
    (hcontact : ∀ᵐ z ∂μ, iidLowerTail n μ (b-z) =
      iidLowerTail (n+1) μ b - L * (z-m)) :
    iidLowerTail (n+1) μ b*((n+1 : ℕ)*m-b) ≤ L*((n+1 : ℕ)*∫ z, (z-m)^2 ∂μ) := by
  let d := n+1
  let x := (d : ℝ)*m
  let P := Measure.pi (fun _ : Fin d => μ)
  let S (y : Fin d → ℝ) := ∑ i, y i
  let A := {y | S y ≤ b}
  have hz : Integrable (fun z : ℝ => z) μ :=
    (integrable_const (1 : ℝ)).mono_nonneg measurable_id.aestronglyMeasurable
      (hμ.mono fun _ h => h.1) (hμ.mono fun _ h => h.2)
  have hS : Integrable S P := by
    change Integrable (fun y : Fin d → ℝ => ∑ i, y i) P
    exact integrable_finsetSum _ fun i _ =>
      (measurePreserving_eval (fun _ : Fin d => μ) i).integrable_comp_of_integrable hz
  have hA : MeasurableSet A := measurableSet_le (measurable_iidSum d) measurable_const
  have h := setIntegral_mono_on (μ := P) (integrable_const (x-b))
    (((integrable_const x).sub hS).integrableOn (s := A)) hA
    (fun y hy => sub_le_sub_left (show S y ≤ b from hy) x)
  rw [setIntegral_const, smul_eq_mul] at h
  have htail : P.real A = iidLowerTail d μ b := (iidLowerTail_eq d μ b).symm
  rw [htail] at h
  have hmoment : (∫ y in A, x-S y ∂P) = L*((d : ℝ)*∫ z, (z-m)^2 ∂μ) :=
    integral_sum_centered_at_quota μ hμ hm hcontact
  change iidLowerTail d μ b * (x-b) ≤ (∫ y in A, x-S y ∂P) at h
  rw [hmoment] at h
  exact h

theorem quota_slope_and_variance_pos {n : ℕ} (μ : Measure ℝ)
    [IsProbabilityMeasure μ] {b m L : ℝ}
    (hμ : ∀ᵐ z ∂μ, z ∈ Set.Icc (0 : ℝ) 1)
    (hm : (∫ z, z ∂μ) = m) (hb : b < (n+1 : ℕ)*m)
    (hp : 0 < iidLowerTail (n+1) μ b)
    (hcontact : ∀ᵐ z ∂μ, iidLowerTail n μ (b-z) =
      iidLowerTail (n+1) μ b - L * (z-m)) :
    0 < L ∧ 0 < ∫ z, (z-m)^2 ∂μ := by
  let d := n+1
  let x := (d : ℝ)*m
  have h := quota_centered_moment_lb μ hμ hm hcontact
  have hV₀ : 0 ≤ ∫ z, (z-m)^2 ∂μ := integral_nonneg fun z => sq_nonneg (z-m)
  have hLV : 0 < L*((d : ℝ)*∫ z, (z-m)^2 ∂μ) :=
    (mul_pos hp (sub_pos.mpr hb)).trans_le h
  have hL : 0 < L := pos_of_mul_pos_left hLV (mul_nonneg (Nat.cast_nonneg _) hV₀)
  exact ⟨hL, pos_of_mul_pos_right (pos_of_mul_pos_right hLV hL.le)
    (Nat.cast_nonneg _)⟩

end Chord
