module

public import Chord.FirstLevelContact
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

/-! Convert the lower bound for the variance derivative into the
secant estimate used in the closing inequalities. -/

open Set

namespace Chord

theorem chord_level_secant_lower {G D : ℝ → ℝ} {u v E : ℝ} (hu : 0 < u) (huv : u ≤ v)
    (hE : 0 < E) (hD : ∀ t ∈ Icc u v, HasDerivAt G (D t) t)
    (hSlope : ∀ t ∈ Icc u v, G u ≤ G t → E+(472/1000)*(G t-G u) ≤ t*D t) :
    E/v*(v-u) ≤ G v-G u := by
  rcases lt_or_eq_of_le huv with huv' | rfl
  · have hv := hu.trans huv'
    let c := E/v
    let F (t : ℝ) := G u+c*(t-u)-G t
    have hc : 0 < c := div_pos hE hv
    have hF (t : ℝ) (ht : t ∈ Icc u v) : HasDerivAt F (c-D t) t := by
      have h := (((hasDerivAt_id t).sub_const u).const_mul c).const_add (G u)
      have h' : HasDerivAt (fun t : ℝ => G u+c*(t-u)) c t := by
        simpa only [id_eq,mul_one] using h
      exact h'.sub (hD t ht)
    have hC : ContinuousOn F (Icc u v) :=
      fun t ht => (hF t ht).continuousAt.continuousWithinAt
    have h₀ : F u ≤ 0 := by simp [F]
    have hBar : ∀ t ∈ Icc u v, F t ≤ 0 := by
      apply le_level_on_Icc_of_deriv_neg_at_level hC h₀
      intro t ht he
      have hE' : G t = G u+c*(t-u) := by dsimp [F] at he; linarith only [he]
      have hGe : G u ≤ G t := by rw [hE']; linarith only [mul_nonneg hc.le (sub_nonneg.mpr ht.1)]
      have hS := hSlope t ht hGe
      have ht' := hu.trans_le ht.1
      have hf : c < D t := by
        have hct : c*t ≤ E := by
          have := mul_le_mul_of_nonneg_left ht.2 hc.le
          rw [show c*v = E by exact div_mul_cancel₀ _ hv.ne'] at this
          exact this
        rcases ht.2.lt_or_eq with hlt | rfl
        · have hct' : c*t < E := by
            have h := mul_lt_mul_of_pos_left hlt hc
            rw [show c*v = E by exact div_mul_cancel₀ _ hv.ne'] at h
            exact h
          have h := mul_nonneg (by norm_num : 0 ≤ (472/1000 : ℝ)) (sub_nonneg.mpr hGe)
          exact (mul_lt_mul_iff_of_pos_right ht').mp (by linarith only [hct',hS,h,mul_comm t (D t)])
        · have hG : G u < G t := by
            rw [hE']
            exact lt_add_of_pos_right _ (mul_pos hc (sub_pos.mpr huv'))
          have h := mul_pos (by norm_num : 0 < (472/1000 : ℝ)) (sub_pos.mpr hG)
          exact (mul_lt_mul_iff_of_pos_right ht').mp (by linarith only [hct,hS,h,mul_comm t (D t)])
      exact ⟨_,sub_neg.mpr hf,hF t ht⟩
    have h := hBar v ⟨huv,le_rfl⟩
    unfold F c at h
    linarith only [h]
  · simp

theorem chord_mean_secants {G₁ G₂ D₁ D₂ : ℝ → ℝ} {u m v a b : ℝ}
    (hum : u < m) (hmv : m < v)
    (hD₁ : ∀ t ∈ Icc u m, HasDerivAt G₁ (-D₁ t) t)
    (hD₂ : ∀ t ∈ Icc m v, HasDerivAt G₂ (-D₂ t) t)
    (hlower : ∀ t ∈ Icc u m, a ≤ D₁ t ∧ D₁ t < 1)
    (hupper : ∀ t ∈ Icc m v, D₂ t ≤ b) :
    ∃ m₁ m₂ : ℝ, a ≤ m₁ ∧ m₁ < 1 ∧ m₂ ≤ b ∧
      G₁ m = G₁ u-m₁*(m-u) ∧ G₂ m = G₂ v+m₂*(v-m) := by
  obtain ⟨x,hx,he₁⟩ := exists_deriv_eq_slope G₁ hum
    (fun t ht => (hD₁ t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hD₁ t ⟨ht.1.le,ht.2.le⟩).differentiableAt.differentiableWithinAt)
  obtain ⟨y,hy,he₂⟩ := exists_deriv_eq_slope G₂ hmv
    (fun t ht => (hD₂ t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hD₂ t ⟨ht.1.le,ht.2.le⟩).differentiableAt.differentiableWithinAt)
  rw [(hD₁ x ⟨hx.1.le,hx.2.le⟩).deriv] at he₁
  rw [(hD₂ y ⟨hy.1.le,hy.2.le⟩).deriv] at he₂
  have h₁ := (eq_div_iff (sub_ne_zero.mpr hum.ne')).mp he₁
  have h₂ := (eq_div_iff (sub_ne_zero.mpr hmv.ne')).mp he₂
  have hl := hlower x ⟨hx.1.le,hx.2.le⟩
  exact ⟨D₁ x,D₂ y,hl.1,hl.2,hupper y ⟨hy.1.le,hy.2.le⟩,
    by linarith only [h₁,neg_mul (D₁ x) (m-u)],by linarith only [h₂,neg_mul (D₂ y) (v-m)]⟩

end Chord
