module

public import BollobasScott.RankFourFull.Branch

@[expose] public section

namespace BollobasScott.RankFour.Full.Cert
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

variable {x : ℝ}

lemma EW (hx : |x| < 1) : E x W = E x D * price x := by
  rw [W,D,EM,EA,EA,EU,ER,EK,ES,EP,ER,EK,Int.cast_one]
  rw [← price_slow hx]
  ring

lemma EB (hx : |x| < 1) : E x B = E x D * price (-x) := by
  have id := price_slow (x := -x) (by rwa [abs_neg])
  rw [slow_neg,tilt_neg,← sub_eq_add_neg] at id
  rw [B,D,EM,ES,ES,EU,ER,EK,ES,EP,ER,EK,Int.cast_one,← id]
  ring

lemma EPr (hx : |x| < 1) : E x Pr = E x D * (1+premium x) := by
  have id : 2 * E x Pr = E x W + E x B := by
    simp only [Pr,W,B,EA,EM,ES,EK,Int.cast_one]
    ring
  rw [EW hx,EB hx] at id
  unfold premium
  linarith only [id]

lemma premium_even (x : ℝ) : premium (-x) = premium x := by
  unfold premium; rw [neg_neg,add_comm (price (-x))]

theorem low_nonneg (p : 0 ≤ x) (hx : |x| < 1) :
    16/5*tilt x^2 ≤ premium x := by
  have h := nonneg (x := x) (by norm_num; exact p)
    (by norm_num; exact (abs_lt.mp hx).2) low_test
  rw [lowPoly,ES,EM,EA,EK,EM,EF,EP,EU,EPr hx] at h
  norm_num at h
  apply le_of_mul_le_mul_left _ (Dpos hx)
  linarith only [h]

theorem low (x : ℝ) (hx : |x| < 1) : 16/5*tilt x^2 ≤ premium x := by
  rcases le_total 0 x with p|p
  · exact low_nonneg p hx
  simpa only [tilt_neg,neg_sq,premium_even] using
    low_nonneg (neg_nonneg.mpr p) (by rwa [abs_neg])

theorem fast_nonneg (p : 0 ≤ x) (hx : |x| < 1) : price x*(1-fast x) ≤ 1 := by
  have le : fastRatio x ≤ fast x := by rw [fast,ite_eq_left p]; exact le_max_right _ _
  unfold fastRatio at le
  have a := (le_div_iff₀ (tilt_pos hx)).mp (sub_le_comm.mp le)
  rw [price,div_mul_eq_mul_div,div_le_iff₀ (slow_pos hx)]
  linarith only [a]

theorem fast_blue (p : 0 ≤ x) (hx : |x| < 1) : price (-x)*(1-fast (-x)) ≤ 1 := by
  obtain ⟨b,i,g,f⟩ := branch p hx
  have h := run_sound i blue_ok
  rw [blue,ES,EM,EM,EA,EB hx,f] at h
  rw [fast_neg]
  apply le_of_mul_le_mul_left _ (mul_pos g (Dpos hx))
  linarith only [h]

theorem fast_bound (x : ℝ) (hx : |x| < 1) : price x*(1-fast x) ≤ 1 := by
  rcases le_total 0 x with p|p
  · exact fast_nonneg p hx
  simpa only [neg_neg] using fast_blue (neg_nonneg.mpr p) (by rwa [abs_neg])

end
end BollobasScott.RankFour.Full.Cert
