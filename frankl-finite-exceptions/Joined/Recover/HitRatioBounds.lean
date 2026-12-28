module

public import Joined.Recover.HitLog
public import Joined.Recover.HitProfileBounds

@[expose] public section

namespace Window.Recover

/-- The log of the adjacent one-hit ratio separates into two profile gaps
and the two explicit errors from Lemma 10.1. -/
theorem hit_log_ratio_error :
    ∃ C > 0, ∀ {N₁ L₁ N₂ L₂ r : ℕ} {α β : ℝ},
      0 < r → 4*r ≤ N₁ → 4*r ≤ N₂ → 0 < L₁ → 0 < L₂ →
      hitMean N₁ L₁ r = 1-α → hitMean N₂ L₂ r = 1+β →
      1-α ≤ (r : ℝ)/((4 : ℕ) : ℝ) → 1+β ≤ (r : ℝ)/((4 : ℕ) : ℝ) →
      0 < oneHit N₁ L₁ r → 0 < oneHit N₂ L₂ r →
      |Real.log (oneHit N₂ L₂ r / oneHit N₁ L₁ r) -
        ((hitLogProfile r 1 - hitLogProfile r (1-α)) -
          (hitLogProfile r 1 - hitLogProfile r (1+β)))| ≤
        C*((2-α)^2/L₁ + (2+β)^2/L₂) := by
  obtain ⟨C,hC,h⟩ := avoidance_log
  refine ⟨C,hC,?_⟩
  intro N₁ L₁ N₂ L₂ r α β hr hN₁ hN₂ hL₁ hL₂ hμ₁ hμ₂ hu₁ hu₂ hp₁ hp₂
  have hcast : ((4 : ℕ) : ℝ) = 4 := by norm_num
  have h₁ := h N₁ L₁ r hr hN₁ hL₁ (by simpa only [hμ₁,hcast] using hu₁)
  have h₂ := h N₂ L₂ r hr hN₂ hL₂ (by simpa only [hμ₂,hcast] using hu₂)
  rw [hμ₁] at h₁
  rw [hμ₂] at h₂
  rw [Real.log_div hp₂.ne' hp₁.ne']
  rw [show Real.log (oneHit N₂ L₂ r) - Real.log (oneHit N₁ L₁ r) -
    ((hitLogProfile r 1 - hitLogProfile r (1-α)) -
      (hitLogProfile r 1 - hitLogProfile r (1+β))) =
      (Real.log (oneHit N₂ L₂ r) - hitLogProfile r (1+β)) -
        (Real.log (oneHit N₁ L₁ r) - hitLogProfile r (1-α)) by ring]
  calc
    _ ≤ _ := abs_sub _ _
    _ ≤ _ := add_le_add h₂ h₁
    _ = _ := by ring

/-- The profile at its center is uniformly bounded below. -/
theorem hit_log_center_lower {r : ℕ} (hr : 2 ≤ r) :
    -(1 : ℝ) ≤ hitLogProfile r 1 := by
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hp : 0 < (r : ℝ)-1 := by linarith
  have hq : 0 < (r : ℝ) := by linarith
  have h := Real.log_le_sub_one_of_pos (div_pos hq hp)
  have hz : (r : ℝ)/((r : ℝ)-1) = (1-1/(r : ℝ))⁻¹ := by field_simp
  rw [hz, Real.log_inv, ← hz] at h
  have he : (r : ℝ)/((r : ℝ)-1)-1=1/((r : ℝ)-1) := by field_simp [hp.ne']; ring
  have hh := mul_le_mul_of_nonneg_left h hp.le
  rw [he,mul_neg,mul_div_cancel₀ _ hp.ne'] at hh
  rw [hitLogProfile,Real.log_one,zero_add]
  linarith only [hh]

/-- Monotonicity of the lower bound for the right profile gap. -/
theorem right_log_gap_mono : MonotoneOn (fun x : ℝ => x - Real.log (1+x)) (Set.Ici 0) := by
  intro x hx y _ hxy
  have hP : 0 < 1+x := by linarith [show 0 ≤ x from hx]
  have hQ : 0 < 1+y := by linarith
  have hh := Real.log_le_sub_one_of_pos (div_pos hQ hP)
  rw [Real.log_div hQ.ne' hP.ne',
    show (1+y)/(1+x)-1=(y-x)/(1+x) by field_simp; ring] at hh
  have h := div_le_self (sub_nonneg.mpr hxy) (show 1 ≤ 1+x by linarith [show 0 ≤ x from hx])
  linarith only [hh.trans h]

/-- Separation in the bounded right tail when its displacement is bounded
away from zero. This supplements the small-displacement estimate. -/
theorem hit_profile_right_separation_medium {r : ℕ} (hr : 2 ≤ r) {α β u : ℝ}
    (hu : 0 < u) (huβ : u ≤ β) (hβ' : β < (r : ℝ)-1)
    (hα : 0 ≤ α) (hα' : α ≤ 1/2)
    (htiny : ((r : ℝ)/((r : ℝ)-1))/2*α^2+4*α^3 ≤ (u-Real.log (1+u))/2) :
    (u-Real.log (1+u))/2 ≤
      (hitLogProfile r 1 - hitLogProfile r (1+β)) -
      (hitLogProfile r 1 - hitLogProfile r (1-α)) := by
  have h₁ := right_log_gap_mono (show u ∈ Set.Ici 0 from hu.le)
    (show β ∈ Set.Ici 0 from hu.le.trans huβ) huβ
  have h₂ := hit_profile_right_lower hr (hu.le.trans huβ) hβ'
  have h₃ := (le_abs_self _).trans (hit_profile_left_error hr hα hα')
  linarith only [h₁,h₂,h₃,htiny]

/-- A logarithmic lower ratio gives a geometric contraction after the
indices are reversed. -/
theorem hit_ratio_reverse {x y c : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h : c ≤ Real.log (y/x)) :
    x ≤ Real.exp (-c)*y := by
  have h₀ := Real.exp_le_exp.mpr h
  rw [Real.exp_log (div_pos hy hx)] at h₀
  have h₁ := (le_div_iff₀ hx).mp h₀
  rw [mul_comm, ← le_div_iff₀ (Real.exp_pos c)] at h₁
  rwa [div_eq_mul_inv,← Real.exp_neg,mul_comm] at h₁

/-- The corresponding forward contraction. -/
theorem hit_ratio_forward {x y c : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h : Real.log (y/x) ≤ -c) :
    y ≤ Real.exp (-c)*x := by
  have h₀ := Real.exp_le_exp.mpr h
  rw [Real.exp_log (div_pos hy hx)] at h₀
  exact (div_le_iff₀ hx).mp h₀

end Window.Recover
