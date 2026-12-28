module

public import Joined.Recover.BridgeProjection
public import Joined.Recover.LogWidthScale

@[expose] public section

namespace Window.Recover

/-- The nearest-width odds have linear error and the bridge score has
quadratic error, as in (9.2). -/
theorem nearest_width_odds_error {n m r W : ℝ}
    (hn : 0 < n) (hm : 0 < m) (hmn : m < n) (hr : 0 < r) (hW : 16 ≤ W)
    (hwn : r*W ≤ n/2) (hmw : |m-r*W| ≤ r) :
    let w := r*W
    let y := m*(n-w)/(w*(n-m))
    0 < y ∧ |y-1| ≤ 3/W ∧
      (Real.sqrt y+(Real.sqrt y)⁻¹)/2-1 ≤ 9/W^2 ∧
      |Real.log y| ≤ 6/W := by
  let w := r*W
  let y := m*(n-w)/(w*(n-m))
  have hWp : 0 < W := by linarith only [hW]
  have hw : 0 < w := mul_pos hr hWp
  have hnm : 0 < n-m := sub_pos.mpr hmn
  have hwm : r ≤ w/4 := by
    have h := mul_le_mul_of_nonneg_left (show 4 ≤ W by linarith only [hW]) hr.le
    change r ≤ (r*W)/4
    linarith only [h]
  have hRange : n/3 ≤ n-m := by
    have hh := (abs_le.mp hmw).2
    change w ≤ n/2 at hwn
    change m-w ≤ r at hh
    linarith only [hh,hwn,hwm,hn]
  have hy : 0 < y := by
    dsimp [y]
    have hn' : 0 < n-w := by change w ≤ n/2 at hwn; linarith only [hn,hwn]
    exact div_pos (mul_pos hm hn') (mul_pos hw hnm)
  have he : y-1 = n*(m-w)/(w*(n-m)) := by
    unfold y
    field_simp [hw.ne',hnm.ne'] <;> ring
  have he' : |y-1| ≤ 3/W := by
    rw [he,abs_div,abs_mul,abs_of_pos hn,abs_of_pos (mul_pos hw hnm)]
    apply (div_le_iff₀ (mul_pos hw hnm)).mpr
    have hh := mul_le_mul_of_nonneg_left (show |m-w| ≤ r from hmw) hn.le
    have h₁ := mul_le_mul_of_nonneg_left hRange hr.le
    have h₂ : 3/W*(w*(n-m))=3*r*(n-m) := by
      dsimp [w]
      field_simp [hWp.ne'] <;> ring
    rw [h₂]
    nlinarith only [hh,h₁]
  have hb : |y-1| ≤ 1/2 := he'.trans ((div_le_iff₀ hWp).mpr (by linarith only [hW]))
  have hy₀ : 1/2 ≤ y := by linarith only [(abs_le.mp hb).1]
  have hs : (1/2 : ℝ) ≤ Real.sqrt y := by
    exact le_of_sq_le_sq (by rw [Real.sq_sqrt hy.le]; linarith only [hy₀]) (by positivity)
  have hs' : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy
  have hRoot : |Real.sqrt y-1| ≤ |y-1| := by
    have hh : |y-1| = |Real.sqrt y-1| *(Real.sqrt y+1) := by
      rw [show y-1=(Real.sqrt y-1)*(Real.sqrt y+1) by nlinarith only [Real.sq_sqrt hy.le],
        abs_mul,abs_of_nonneg (by positivity : 0 ≤ Real.sqrt y+1)]
    rw [hh]
    exact le_mul_of_one_le_right (abs_nonneg _) (by linarith only [hs])
  have hScore : (Real.sqrt y+(Real.sqrt y)⁻¹)/2-1 ≤ 9/W^2 := by
    have hId : (Real.sqrt y+(Real.sqrt y)⁻¹)/2-1=(Real.sqrt y-1)^2/(2*Real.sqrt y) := by
      field_simp [hs'.ne'] <;> ring
    rw [hId]
    have hv := hRoot.trans he'
    calc
      _ ≤ (Real.sqrt y-1)^2 := div_le_self (sq_nonneg _) (by linarith only [hs])
      _ ≤ (3/W)^2 := by
        have h := mul_le_mul hv hv (abs_nonneg _) (by positivity : 0 ≤ 3/W)
        rw [← pow_two,← pow_two,sq_abs] at h
        exact h
      _ = _ := by ring
  have hLog₁ : Real.log y ≤ |y-1| := (Real.log_le_sub_one_of_pos hy).trans (le_abs_self _)
  have hLog₂ : -Real.log y ≤ 2*|y-1| := by
    rw [← Real.log_inv]
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hy)
    refine h.trans ?_
    have he : y⁻¹-1 = (1-y)/y := by field_simp [hy.ne']
    rw [he,div_le_iff₀ hy]
    have h₁ := mul_le_mul_of_nonneg_left hy₀ (show 0 ≤ 2*|y-1| by positivity)
    linarith only [h₁,neg_abs_le (y-1)]
  have hLog : |Real.log y| ≤ 6/W := by
    rw [abs_le]
    constructor
    · have h := mul_le_mul_of_nonneg_left he' (show (0 : ℝ) ≤ 2 by norm_num)
      rw [show 2*(3/W)=6/W by ring] at h
      exact neg_le.mp (hLog₂.trans h)
    · exact (hLog₁.trans he').trans (div_le_div_of_nonneg_right (by norm_num) hWp.le)
  exact ⟨hy,he',hScore,hLog⟩

end Window.Recover
