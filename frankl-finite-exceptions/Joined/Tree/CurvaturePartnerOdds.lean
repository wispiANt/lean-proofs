module

public import Mathlib.Tactic

@[expose] public section

namespace WindowTree

/-- The partner's exact conditional odds differ from the central
coefficient by the part imbalance, with the finite population
correction retained. -/
theorem curvature_partner_odds (r n k : ℝ) (hr : 1 < r) (hn : 0 < n) (hk : 0 ≤ k)
    (hkn : 2*k ≤ n) :
    |k/(n-k)-(r-1)⁻¹| ≤ 2* |r*k/n-1| /(r-1) := by
  have hn' : 0 < n-k := by linarith
  have hq : 0 ≤ n/(n-k) := by positivity
  have h := (div_le_iff₀ hn').mpr (by linarith : n ≤ 2*(n-k))
  calc
    _ = |(r*k/n-1)*(n/(n-k))/(r-1)| := by
      congr 1
      field_simp [hr.ne',hn.ne',hn'.ne']
      <;> ring
    _ = |r*k/n-1| *(n/(n-k))/(r-1) := by
      rw [abs_div,abs_mul,abs_of_nonneg hq,abs_of_pos (sub_pos.mpr hr)]
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr hr.le)
      simpa only [mul_comm (2 : ℝ)] using mul_le_mul_of_nonneg_left h (abs_nonneg (r*k/n-1))

/-- The two-part exact conditional score mean differs from the
common central factor by the two size imbalances separately. -/
theorem curvature_partner_score_odds (r m N K g x y : ℝ)
    (hr : 1 < r) (hm : 0 < m) (hN : 0 < N) (hK : 0 ≤ K) (hg : 0 ≤ g)
    (hKm : 2*K ≤ m) (hgN : 2*g ≤ N) :
    |-(K/(m-K))*x-(g/(N-g))*y+(r-1)⁻¹*(x+y)| ≤
      (2* |r*K/m-1| * |x|+2* |r*g/N-1| * |y|)/(r-1) := by
  rw [show -(K/(m-K))*x-(g/(N-g))*y+(r-1)⁻¹*(x+y) =
    -(K/(m-K)-(r-1)⁻¹)*x+(-(g/(N-g)-(r-1)⁻¹)*y) by ring]
  refine (abs_add_le _ _).trans ?_
  simp only [abs_mul,abs_neg,add_div]
  refine add_le_add ?_ ?_
  · exact (mul_le_mul_of_nonneg_right (curvature_partner_odds r m K hr hm hK hKm) (abs_nonneg x)).trans_eq
      (by ring)
  · exact (mul_le_mul_of_nonneg_right (curvature_partner_odds r N g hr hN hg hgN) (abs_nonneg y)).trans_eq
      (by ring)

end WindowTree
