module

public import Chord.RatioWeights
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section

open MeasureTheory Set

namespace Chord

noncomputable def ratioWeight (m : ℕ) (a t : ℝ) : ℝ :=
  1/(1+a*t)^(m+1)

theorem weighted_integrals_two_crossings (m : ℕ) {a b c l u : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hbc : b < c) (hl : 0 ≤ l) (hlu : l < u)
    (μ : Measure ℝ) (q : ℝ → ℝ) (hqₗ : q l = 0) (hqᵤ : q u = 0)
    (hq : ∀ t > 0, 0 ≤ ((t-l)*(t-u))*q t)
    (hIA : IntegrableOn (fun t => ratioWeight m a t*q t) (Ioi 0) μ)
    (hIB : IntegrableOn (fun t => ratioWeight m b t*q t) (Ioi 0) μ)
    (hIC : IntegrableOn (fun t => ratioWeight m c t*q t) (Ioi 0) μ)
    (hB : (∫ t in Ioi 0, ratioWeight m b t*q t ∂μ) = 0) :
    0 ≤ (∫ t in Ioi 0, ratioWeight m a t*q t ∂μ) ∨
      0 ≤ (∫ t in Ioi 0, ratioWeight m c t*q t ∂μ) := by
  obtain ⟨c₁,hc₁,c₃,hc₃,hW⟩ := three_binomial_weight_coefficients m ha hab hbc hl hlu
  let A := ∫ t in Ioi 0, ratioWeight m a t*q t ∂μ
  let B := ∫ t in Ioi 0, ratioWeight m b t*q t ∂μ
  let C := ∫ t in Ioi 0, ratioWeight m c t*q t ∂μ
  let F (t : ℝ) := (c₁*ratioWeight m a t+c₃*ratioWeight m c t-ratioWeight m b t)*q t
  have hF (t : ℝ) (ht : t ∈ Ioi 0) : 0 ≤ F t := by
    have h : 0 ≤ ((t-l)*(t-u))*(c₁*ratioWeight m a t+c₃*ratioWeight m c t-ratioWeight m b t) := by
      simpa only [ratioWeight, mul_one_div] using hW t ht.le
    rcases lt_trichotomy t l with htl | rfl | hlt
    · have hp : 0 < (t-l)*(t-u) :=
        mul_pos_of_neg_of_neg (sub_neg.mpr htl) (sub_neg.mpr (htl.trans hlu))
      exact mul_nonneg (nonneg_of_mul_nonneg_right h hp) (nonneg_of_mul_nonneg_right (hq t ht) hp)
    · simp [F,hqₗ]
    · rcases lt_trichotomy t u with htu | rfl | hut
      · have hn : (t-l)*(t-u) < 0 :=
          mul_neg_of_pos_of_neg (sub_pos.mpr hlt) (sub_neg.mpr htu)
        exact mul_nonneg_of_nonpos_of_nonpos (nonpos_of_mul_nonneg_right h hn)
          (nonpos_of_mul_nonneg_right (hq t ht) hn)
      · simp [F,hqᵤ]
      · have hp : 0 < (t-l)*(t-u) := mul_pos (sub_pos.mpr hlt) (sub_pos.mpr hut)
        exact mul_nonneg (nonneg_of_mul_nonneg_right h hp) (nonneg_of_mul_nonneg_right (hq t ht) hp)
  have he : (∫ t in Ioi 0, F t ∂μ) = c₁*A+c₃*C-B := by
    let U (t : ℝ) := c₁*(ratioWeight m a t*q t)
    let W (t : ℝ) := c₃*(ratioWeight m c t*q t)
    let Z (t : ℝ) := ratioWeight m b t*q t
    have he : F = U+W-Z := by
      funext t
      simp only [F,U,W,Z,Pi.sub_apply,Pi.add_apply]
      ring
    have hU : IntegrableOn U (Ioi 0) μ := hIA.const_mul c₁
    have hW : IntegrableOn W (Ioi 0) μ := hIC.const_mul c₃
    have hZ : IntegrableOn Z (Ioi 0) μ := hIB
    rw [he]
    change (∫ t in Ioi 0, ((U+W) t-Z t) ∂μ) = _
    rw [integral_sub (hU.add hW) hZ]
    change (∫ t in Ioi 0, (U t+W t) ∂μ) - (∫ t in Ioi 0, Z t ∂μ) = _
    rw [integral_add hU hW]
    dsimp [U,W,Z,A,B,C]
    rw [integral_const_mul,integral_const_mul]
  have H := setIntegral_nonneg (μ := μ) measurableSet_Ioi hF
  change B = 0 at hB
  rw [he,hB,sub_zero] at H
  change 0 ≤ A ∨ 0 ≤ C
  by_contra! h
  exact (add_neg (mul_neg_of_pos_of_neg hc₁ h.1) (mul_neg_of_pos_of_neg hc₃ h.2)).not_ge H

end Chord
