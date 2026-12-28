module

public import Mathlib.Tactic

@[expose] public section

open Finset

namespace WindowTree

variable {Ω : Type*}

/-- One-label correction in the overlapping trial. It uses bounds
on the two signed pairings with the derivative and on the second
moments, without taking absolute values before averaging the
first-order terms. -/
theorem curvature_overlap_score_correction (S : Finset Ω) (w a x d e : Ω → ℝ)
    (h h' : ℝ → ℝ) (C D E V W : ℝ)
    (hC : 0 ≤ C) (hw : ∀ z ∈ S, 0 ≤ w z) (ha : ∀ z ∈ S, |a z| ≤ 1)
    (htaylor : ∀ u v, |h (u+v)-h u-h' u*v| ≤ C*v^2)
    (hd : |∑ z ∈ S, w z*a z*(h' (x z)*d z)| ≤ D)
    (he : |∑ z ∈ S, w z*a z*(h' (x z)*e z)| ≤ E)
    (hd₂ : (∑ z ∈ S, w z*(d z)^2) ≤ V)
    (he₂ : (∑ z ∈ S, w z*(e z)^2) ≤ W) :
    |∑ z ∈ S, w z*a z*(h (x z + (d z-e z))-h (x z))| ≤ D+E+2*C*(V+W) := by
  let r z := h (x z+(d z-e z))-h (x z)-h' (x z)*(d z-e z)
  have hr (z : Ω) (hz : z ∈ S) : |w z*a z*r z| ≤ 2*C*(w z*(d z)^2 + w z*(e z)^2) := by
    rw [abs_mul,abs_mul,abs_of_nonneg (hw z hz)]
    have hr₀ := htaylor (x z) (d z-e z)
    change |r z| ≤ _ at hr₀
    have hsq : (d z-e z)^2 ≤ 2*((d z)^2+(e z)^2) := by nlinarith [sq_nonneg (d z+e z)]
    have h := mul_le_mul (mul_le_mul_of_nonneg_left (ha z hz) (hw z hz))
      (hr₀.trans (mul_le_mul_of_nonneg_left hsq hC)) (abs_nonneg _) (by simpa using hw z hz)
    simpa only [mul_one, mul_add] using h.trans_eq (by ring)
  have hR : |∑ z ∈ S, w z*a z*r z| ≤ 2*C*(V+W) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum hr).trans ?_
    rw [← mul_sum, sum_add_distrib]
    exact mul_le_mul_of_nonneg_left (add_le_add hd₂ he₂) (by positivity)
  have hsum :
      (∑ z ∈ S, w z*a z*(h (x z + (d z-e z))-h (x z))) =
        (∑ z ∈ S, w z*a z*(h' (x z)*d z)) -
        (∑ z ∈ S, w z*a z*(h' (x z)*e z)) +
        (∑ z ∈ S, w z*a z*r z) := by
    rw [← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl (fun z _ => by dsimp [r]; ring)
  rw [hsum]
  exact (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add hd he)) hR)

end WindowTree
