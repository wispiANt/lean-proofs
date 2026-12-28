module

public import Joined.PoissonCompound
public import Joined.PoissonStein

@[expose] public section

/-! Removing one mark from a sum of independent identically distributed
marks gives the size-biased summation used in the jump term of Stein's identity. -/

open Set MeasureTheory ProbabilityTheory Finset
open scoped NNReal

noncomputable section

namespace Diffuse

def markSum {n : ℕ} (w : Fin n → ℝ) : ℝ := ∑ i, w i

private theorem markSum_measurable {n : ℕ} : Measurable (markSum (n := n)) :=
  Finset.measurable_sum _ fun i _ => measurable_pi_apply i

theorem poisson_mark_mecke_fixed_count (n : ℕ) (Q : ProbabilityMeasure ℝ)
    (hQ : (Q : Measure ℝ) (Icc (-1:ℝ) 1)ᶜ = 0)
    (f : ℝ → ℝ) (hf : Measurable f) (B : ℝ) (hB : ∀ x, |f x| ≤ B) :
    (∫ w : Fin (n+1) → ℝ, markSum w * f (markSum w) ∂Measure.pi (fun _ => (Q : Measure ℝ))) =
      ((n+1:ℕ):ℝ) * ∫ z, z*(∫ w : Fin n → ℝ, f (z+markSum w)
        ∂Measure.pi (fun _ => (Q : Measure ℝ))) ∂(Q : Measure ℝ) := by
  let ν := (Q : Measure ℝ)
  let μ₀ := Measure.pi (fun _ : Fin n => ν)
  let μ₁ := Measure.pi (fun _ : Fin (n+1) => ν)
  have hρ : ∀ᵐ z ∂ν, |z| ≤ 1 := by
    filter_upwards [mem_ae_iff.mpr hQ] with z hz
    exact abs_le.mpr hz
  have hW (i : Fin (n+1)) : ∀ᵐ w ∂μ₁, |w i| ≤ 1 :=
    (measurePreserving_eval (fun _ : Fin (n+1) => ν) i).quasiMeasurePreserving.ae hρ
  have hi (i : Fin (n+1)) : Integrable (fun w : Fin (n+1) → ℝ => w i * f (markSum w)) μ₁ := by
    apply (integrable_const B).mono' ((measurable_pi_apply i).mul
      (hf.comp markSum_measurable)).aestronglyMeasurable
    filter_upwards [hW i] with w hw
    change ‖w i*f (markSum w)‖ ≤ B
    rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (hB _) (abs_nonneg _)).trans
      (mul_le_of_le_one_left ((abs_nonneg _).trans (hB 0)) hw)
  have hI : Integrable (fun p : ℝ × (Fin n → ℝ) => p.1*f (p.1+markSum p.2)) (ν.prod μ₀) := by
    have hm : Measurable (fun p : ℝ × (Fin n → ℝ) => p.1*f (p.1+markSum p.2)) :=
      measurable_fst.mul (hf.comp (measurable_fst.add (markSum_measurable.comp measurable_snd)))
    apply (integrable_const B).mono' hm.aestronglyMeasurable
    filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := μ₀)).ae hρ] with p hp
    change ‖p.1*f (p.1+markSum p.2)‖ ≤ B
    rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (hB _) (abs_nonneg _)).trans
      (mul_le_of_le_one_left ((abs_nonneg _).trans (hB 0)) hp)
  have hEach (i : Fin (n+1)) :
      (∫ w : Fin (n+1) → ℝ, w i * f (markSum w) ∂μ₁) =
        ∫ z, z*(∫ w : Fin n → ℝ, f (z+markSum w) ∂μ₀) ∂ν := by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i
    have he : MeasurePreserving e μ₁ (ν.prod μ₀) :=
      measurePreserving_piFinSuccAbove (fun _ => ν) i
    rw [← he.symm.integral_comp' (fun w : Fin (n+1) → ℝ => w i*f (markSum w))]
    have hj (p : ℝ × (Fin n → ℝ)) : e.symm p i*f (markSum (e.symm p)) =
        p.1*f (p.1+markSum p.2) := by
      have hsum : markSum (e.symm p) = p.1+markSum p.2 := by
        unfold markSum
        rw [i.sum_univ_succAbove]
        simp only [e,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,Equiv.coe_fn_mk,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]
      rw [hsum]
      simp [e,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv]
    change (∫ p, e.symm p i*f (markSum (e.symm p)) ∂ν.prod μ₀) = _
    simp_rw [hj]
    rw [integral_prod _ hI]
    simp_rw [integral_const_mul]
  change (∫ w, markSum w * f (markSum w) ∂μ₁) = _
  simp_rw [show ∀ w : Fin (n+1) → ℝ, markSum w*f (markSum w) =
    ∑ i, w i*f (markSum w) from fun w => sum_mul _ _ _]
  rw [integral_finsetSum _ (fun i _ => hi i)]
  simp_rw [hEach]
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

end Diffuse
