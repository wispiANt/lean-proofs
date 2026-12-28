module

public import Joined.Recover.WidthRate

@[expose] public section

open Finset

namespace Window.Recover

/-- A bound for the two positive-rank tails in Lemma 10.3. Completing the
square gives an integrable exponential envelope in the rescaled rank. -/
theorem nearby_rank_exp_envelope {v b c x : ℝ} (hv : 0 < v) (hb : 0 < b)
    (hc : 0 < c) (hcv : 4*v ≤ c) (hx : 0 ≤ x) :
    Real.exp (3*v*x-c*min x (x^2*v^2/b)) ≤
      Real.exp (4*b/c)*Real.exp (-v*x) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  rcases le_total x (x^2*v^2/b) with h | h
  · rw [min_eq_left h]
    have hh := mul_le_mul_of_nonneg_right hcv hx
    nlinarith only [hh,show 0 ≤ 4*b/c by positivity]
  · rw [min_eq_right h]
    have hsq := sq_nonneg (c*(v*x)-2*b)
    have hden : 0 < b*c := mul_pos hb hc
    apply (mul_le_mul_iff_of_pos_right hden).mp
    have he₁ : (3*v*x-c*(x^2*v^2/b))*(b*c) =
        3*b*c*(v*x)-(c*(v*x))^2 := by field_simp [hb.ne']
    have he₂ : (4*b/c+-v*x)*(b*c) = 4*b^2-b*c*(v*x) := by field_simp [hc.ne']; ring
    rw [he₁,he₂]
    nlinarith only [hsq]

set_option maxHeartbeats 900000 in
/-- The rescaled upper tail of the rank-count bound vanishes as the
rescaled cutoff grows, with an explicit constant for each window size. -/
theorem nearby_rank_sum {v b c s : ℝ} (hv : 0 < v) (hv' : v ≤ 1)
    (hb : 0 < b) (hc : 0 < c) (hcv : 4*v ≤ c)
    (J K : ℕ) (hJ : s ≤ v*J) :
    ∑ j ∈ range K, Real.exp (3*v*(J+j : ℕ)-c*min (((J+j : ℕ) : ℝ)) (((J+j : ℕ) : ℝ)^2*v^2/b)) ≤
      2*Real.exp (4*b/c)*Real.exp (-s)/v := by
  let q := Real.exp (-v)
  have hq₀ : 0 ≤ q := (Real.exp_pos _).le
  have hq₁ : q < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hv)
  have hDen : v/2 ≤ 1-q := width_exp_denominator hv.le hv'
  have hG : ∑ j ∈ range K, q^j ≤ 1/(1-q) := by
    simpa using (geom_sum_Ico_le_of_lt_one (m := 0) (n := K) hq₀ hq₁)
  calc
    _ ≤ ∑ j ∈ range K, Real.exp (4*b/c)*Real.exp (-v*((J+j : ℕ) : ℝ)) :=
      sum_le_sum fun j _ => nearby_rank_exp_envelope hv hb hc hcv (by positivity)
    _ = (Real.exp (4*b/c)*Real.exp (-v*J)) * ∑ j ∈ range K, q^j := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      push_cast
      rw [show -v*((J : ℝ)+j) = -v*J+(j : ℝ)*(-v) by ring,Real.exp_add,Real.exp_nat_mul]
      ring
    _ ≤ (Real.exp (4*b/c)*Real.exp (-s))*(1/(1-q)) := by
      gcongr
      linarith only [hJ]
    _ ≤ _ := by
      have hB : 1/(1-q) ≤ 2/v := by
        rw [div_le_div_iff₀ (by linarith only [hq₁]) hv]
        linarith only [hDen]
      have h := mul_le_mul_of_nonneg_left hB
        (show 0 ≤ Real.exp (4*b/c)*Real.exp (-s) by positivity)
      refine h.trans_eq ?_
      ring

/-- Combine the probabilities of the nearby-zero event and the barrier
event by a square-root bound. No independence of the events is required. -/
theorem local_events_sqrt {p a b : ℝ} (hp : 0 ≤ p)
    (ha : p ≤ a) (hb : p ≤ b) : p ≤ Real.sqrt (a*b) := by
  have h := mul_le_mul ha hb hp (hp.trans ha)
  exact Real.le_sqrt_of_sq_le (by simpa [pow_two] using h)

end Window.Recover
