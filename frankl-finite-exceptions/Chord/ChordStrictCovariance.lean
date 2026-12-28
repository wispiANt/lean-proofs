module

public import Chord.ChordCurvatureMomentComparison

@[expose] public section

/-! Strict covariance for two increasing coordinates under a
probability measure with mass on two separated sets. -/

open Set MeasureTheory Filter

namespace Chord

theorem realCovariance_pos_of_strictMonoOn
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {S U W : Set ℝ} {f g : ℝ → ℝ}
    (hS : MeasurableSet S) (hs : ∀ᵐ x ∂μ, x ∈ S)
    (hf : StrictMonoOn f S) (hg : StrictMonoOn g S)
    (hU : U ⊆ S) (hW : W ⊆ S) (hsep : ∀ x ∈ U, ∀ y ∈ W, x < y)
    (hmU : 0 < μ U) (hmW : 0 < μ W)
    (hfi : Integrable f μ) (hgi : Integrable g μ) (hfg : Integrable (fun x => f x*g x) μ) :
    0 < realCovariance μ f g := by
  let Z (p : ℝ × ℝ) := (f p.1-f p.2)*(g p.1-g p.2)
  have h₁ : Integrable (fun p : ℝ × ℝ => f p.1*g p.1) (μ.prod μ) :=
    hfg.comp_fst μ
  have h₂ : Integrable (fun p : ℝ × ℝ => f p.2*g p.2) (μ.prod μ) :=
    hfg.comp_snd μ
  have h₃ := hfi.mul_prod hgi
  have h₄ := hgi.mul_prod hfi
  have he : Z = fun p => (f p.1*g p.1+f p.2*g p.2)-(f p.1*g p.2+g p.1*f p.2) := by
    funext p
    unfold Z
    ring
  have hi : Integrable Z (μ.prod μ) := by
    rw [he]
    exact (h₁.add h₂).sub (h₃.add h₄)
  have hp : ∀ᵐ p ∂μ.prod μ, p.1 ∈ S ∧ p.2 ∈ S :=
    (Measure.ae_prod_iff_ae_ae ((hS.preimage measurable_fst).inter
      (hS.preimage measurable_snd))).mpr
      (hs.mono fun _ hx => hs.mono fun _ hy => ⟨hx,hy⟩)
  have hnonneg : 0 ≤ᵐ[μ.prod μ] Z := hp.mono fun p ⟨hx,hy⟩ => by
    change 0 ≤ (f p.1-f p.2)*(g p.1-g p.2)
    rcases le_total p.1 p.2 with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hf.monotoneOn hx hy h))
        (sub_nonpos.mpr (hg.monotoneOn hx hy h))
    · exact mul_nonneg (sub_nonneg.mpr (hf.monotoneOn hy hx h))
        (sub_nonneg.mpr (hg.monotoneOn hy hx h))
  have hrect : U ×ˢ W ⊆ Function.support Z := by
    intro p hp
    have hlt := hsep p.1 hp.1 p.2 hp.2
    exact (mul_pos_of_neg_of_neg (sub_neg.mpr (hf (hU hp.1) (hW hp.2) hlt))
      (sub_neg.mpr (hg (hU hp.1) (hW hp.2) hlt))).ne'
  have hpos : 0 < ∫ p, Z p ∂μ.prod μ := (integral_pos_iff_support_of_nonneg_ae hnonneg hi).mpr
    ((by rw [Measure.prod_prod]; exact pos_iff_ne_zero.mpr (mul_ne_zero hmU.ne' hmW.ne') : 0 < μ.prod μ (U ×ˢ W)).trans_le
      (measure_mono hrect))
  have hZ : (∫ p, Z p ∂μ.prod μ) = 2*realCovariance μ f g := by
    have hsub := integral_sub (h₁.add h₂) (h₃.add h₄)
    have hsum₁ := integral_add h₁ h₂
    have hsum₂ := integral_add h₃ h₄
    simp only [Pi.add_apply] at hsub hsum₁ hsum₂
    rw [he,hsub,hsum₁,hsum₂]
    change (∫ p, (fun x => f x*g x) p.1 ∂μ.prod μ)+
      (∫ p, (fun x => f x*g x) p.2 ∂μ.prod μ)-
      ((∫ p, f p.1*g p.2 ∂μ.prod μ)+(∫ p, g p.1*f p.2 ∂μ.prod μ)) = _
    rw [integral_fun_fst (μ := μ) (ν := μ) (fun x => f x*g x),
      integral_fun_snd (μ := μ) (ν := μ) (fun x => f x*g x),
      integral_prod_mul (μ := μ) (ν := μ) f g,integral_prod_mul (μ := μ) (ν := μ) g f]
    simp only [probReal_univ,one_smul,realCovariance]
    ring
  linarith only [hpos,hZ]

end Chord
