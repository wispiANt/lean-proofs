module

public import Joined.WindowMerge.SlotBilinear

@[expose] public section

open MeasureTheory
namespace WindowMerge
noncomputable section
attribute [local instance] startLettersMeasurable startLettersSingleton

private theorem weighted_sqrt {I : Type*} [Fintype I] (w a : I → ℝ)
    (hw₀ : ∀ r, 0 ≤ w r) (hw : ∑ r, w r = 1) (ha : ∀ r, 0 ≤ a r) :
    (∑ r, w r*Real.sqrt (a r)) ≤ Real.sqrt (∑ r, w r*a r) := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun r => Real.sqrt (w r))
    (fun r => Real.sqrt (w r)*Real.sqrt (a r))
  simpa only [mul_pow,← mul_assoc,← sq,Real.sq_sqrt (hw₀ _),Real.sq_sqrt (ha _),
    hw,Real.sqrt_one,one_mul] using h

private theorem unit_integral_square {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Ω → ℝ) (hf : ∀ x, |F x| ≤ 1) :
    Real.sqrt (∫ x, (F x)^2 ∂μ) ≤ 1 := by
  refine (Real.sqrt_le_sqrt ?_).trans_eq Real.sqrt_one
  by_cases hi : Integrable (fun x => (F x)^2) μ
  · have h (x) : (F x)^2 ≤ (1:ℝ) := by
      simpa using pow_le_pow_left₀ (abs_nonneg _) (hf x) 2
    simpa using integral_mono hi (integrable_const (1:ℝ)) h
  rw [integral_undef hi]
  exact zero_le_one

theorem slot_bilinear_sub {n : ℕ} (v : Fin n → Fin 3 → ℝ) (κ s t : ℝ)
    (F G f g : (Fin n → Fin 3) → ℝ) :
    slotBilinear v κ s t F G-slotBilinear v κ s t f g =
      slotBilinear v κ s t (F-f) G+slotBilinear v κ s t f (G-g) := by
  simp only [slotBilinear,← Finset.sum_sub_distrib,← Finset.sum_add_distrib,Pi.sub_apply]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

set_option maxHeartbeats 800000 in
theorem slot_smooth_replacement {I : Type*} [Fintype I] (n : I → ℕ) (w : I → ℝ)
    (hw₀ : ∀ r, 0 ≤ w r) (hw : ∑ r, w r = 1)
    (v : (r : I) → Fin (n r) → Fin 3 → ℝ) (κ L R τ s t : ℝ)
    (hs₁ : L ≤ s) (hs₂ : s ≤ R) (hz₁ : L ≤ s+t) (hz₂ : s+t ≤ R)
    (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) (hv : ∀ r i a, |v r i a| ≤ τ)
    (hclip : κ*(|s|+|t|)*(2*τ) ≤ 3/100)
    (hu : ∀ r i, ∀ e : StartLetters, 0 ≤ startUnmarkedMass (v r i) κ L R (e 0) (e 1) (e 2))
    (F G f g : (r : I) → (Fin (n r) → Fin 3) → ℝ)
    (hf : ∀ r x, |f r x| ≤ 1) (hG : ∀ r y, |G r y| ≤ 1) :
    let ν (r : I) := Measure.pi (fun i => startOneTripleMeasure (v r i) κ L R)
    let a := ∑ r, w r*(∫ x, ((F r-f r) (fun i => startOneTripleAStrict (x i) s))^2 ∂ν r)
    let b := ∑ r, w r*(∫ x, ((G r-g r) (fun i => startOneTripleBStrict s (x i) t))^2 ∂ν r)
    |(∑ r, w r*slotBilinear (v r) κ s t (F r) (G r))-
      (∑ r, w r*slotBilinear (v r) κ s t (f r) (g r))| ≤
        80*κ*τ*(Real.sqrt a+Real.sqrt b) := by
  intro ν a b
  haveI (r : I) (i : Fin (n r)) : IsProbabilityMeasure (startOneTripleMeasure (v r i) κ L R) :=
    start_one_triple_probability _ _ _ _ (hs₁.trans hs₂) hκ (hu r i)
  haveI (r : I) : IsProbabilityMeasure (ν r) := by unfold ν; infer_instance
  let A (r) := ∫ x, ((F r-f r) (fun i => startOneTripleAStrict (x i) s))^2 ∂ν r
  let B (r) := ∫ x, ((G r-g r) (fun i => startOneTripleBStrict s (x i) t))^2 ∂ν r
  let C := 80*κ*τ
  have hC : 0 ≤ C := by unfold C; positivity
  have hA (r) : 0 ≤ A r := integral_nonneg fun _ => sq_nonneg _
  have hB (r) : 0 ≤ B r := integral_nonneg fun _ => sq_nonneg _
  have h (r) :
      |slotBilinear (v r) κ s t (F r) (G r)-slotBilinear (v r) κ s t (f r) (g r)| ≤
        C*(Real.sqrt (A r)+Real.sqrt (B r)) := by
    rw [slot_bilinear_sub,mul_add]
    have H := slot_bilinear_bound (v r) κ L R τ s t hs₁ hs₂ hz₁ hz₂ hκ hτ (hv r) hclip (hu r)
    have h₁ := unit_integral_square (ν r)
      (fun x => G r (fun i => startOneTripleBStrict s (x i) t)) (fun _ => hG r _)
    have h₂ := unit_integral_square (ν r)
      (fun x => f r (fun i => startOneTripleAStrict (x i) s)) (fun _ => hf r _)
    exact (abs_add_le _ _).trans (add_le_add
      ((H (F r-f r) (G r)).trans (mul_le_of_le_one_right (mul_nonneg hC (Real.sqrt_nonneg _)) h₁))
      ((H (f r) (G r-g r)).trans (mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right hC h₂) (Real.sqrt_nonneg _))))
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (b :=
    ∑ r, C*(w r*Real.sqrt (A r)+w r*Real.sqrt (B r))) (Finset.sum_le_sum ?_) ?_)
  · intro r _
    rw [← mul_sub,abs_mul,abs_of_nonneg (hw₀ r),← mul_add,mul_left_comm C]
    exact mul_le_mul_of_nonneg_left (h r) (hw₀ r)
  rw [← Finset.mul_sum,Finset.sum_add_distrib]
  exact mul_le_mul_of_nonneg_left (add_le_add (weighted_sqrt w A hw₀ hw hA)
    (weighted_sqrt w B hw₀ hw hB)) hC
end
end WindowMerge
