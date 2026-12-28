module

public import Mathlib.Tactic

@[expose] public section

namespace Window.Pairs
noncomputable section

/-- The deterministic coefficient errors in the conditional contrast
and partner means of §32.6(1). The size errors are relative to one
central row; the resulting coefficient errors are absolute. -/
theorem split_mean_coefficient_errors (r m k l ε : ℝ)
    (hr : 3 ≤ r) (hm : 0 < m) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1/2)
    (hk : |k-m/r| ≤ ε*(m/r)) (hl : |l-m/r| ≤ ε*(m/r)) :
    |(k-l)/(k+l)| ≤ 2*ε ∧
      |l/(m-k)-1/(r-1)| ≤ 2*ε/(r-1) := by
  let a := m/r
  have hr₀ : 0 < r := by linarith
  have ha : 0 < a := div_pos hm hr₀
  have hma : m = r*a := by dsimp [a]; field_simp
  change |k-a| ≤ ε*a at hk
  change |l-a| ≤ ε*a at hl
  have hk' : a-ε*a ≤ k ∧ k ≤ a+ε*a := by
    have h := abs_le.mp hk
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hl' : a-ε*a ≤ l ∧ l ≤ a+ε*a := by
    have h := abs_le.mp hl
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have ha₂ : ε*a ≤ a/2 := by nlinarith only [mul_le_mul_of_nonneg_right hε₁ ha.le]
  have hs : a ≤ k+l := by linarith [hk'.1,hl'.1]
  have hpos : 0 < k+l := ha.trans_le hs
  constructor
  · rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    have h : |k-a-(l-a)| ≤ |k-a|+|l-a| := by
      simpa only [sub_zero,zero_sub,abs_neg] using abs_sub_le (k-a) 0 (l-a)
    rw [show k-a-(l-a) = k-l by ring] at h
    nlinarith only [h, hk, hl, mul_le_mul_of_nonneg_left hs hε]
  · have hR : 0 < r-1 := by linarith
    have hd : r*a ≤ 2*(m-k) := by
      have h := mul_le_mul_of_nonneg_right (show r ≤ 2*(r-1-ε) by linarith) ha.le
      nlinarith only [hk'.2, hma, h]
    have hD : 0 < m-k := by nlinarith only [hd, hma, hm]
    have he :
        l/(m-k)-1/(r-1) = ((r-1)*(l-a)+(k-a))/((m-k)*(r-1)) := by
      have hda : 0 < r*a-k := by simpa only [hma] using hD
      rw [hma]
      field_simp [ne_of_gt hda, ne_of_gt hR]
      ring
    rw [he, abs_div, abs_of_pos (mul_pos hD hR), div_le_iff₀ (mul_pos hD hR)]
    have htri := abs_add_le ((r-1)*(l-a)) (k-a)
    rw [abs_mul, abs_of_pos hR] at htri
    calc
      _ ≤ (r-1)*(ε*a)+ε*a :=
        htri.trans (add_le_add (mul_le_mul_of_nonneg_left hl hR.le) hk)
      _ = ε*(r*a) := by ring
      _ ≤ ε*(2*(m-k)) := mul_le_mul_of_nonneg_left hd hε
      _ = _ := by field_simp

end
end Window.Pairs
