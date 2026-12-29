module

public import Mathlib

@[expose] public section

/-! The quadratic interpolation for the probability bounds. -/
namespace Myers.Three

def f (l h c t : ℚ) := l - t*h + t^2*c

theorem between {l h c a b t : ℚ} (hab : a < b) (hat : a ≤ t) (htb : t ≤ b)
    (ha : 0 ≤ f l h c a) (hb : 0 ≤ f l h c b)
    (hm : 0 ≤ l-(a+b)/2*h+a*b*c) : 0 ≤ f l h c t := by
  apply nonneg_of_mul_nonneg_right _ (sq_pos_of_pos (sub_pos.mpr hab))
  have h1 := mul_nonneg (sq_nonneg (b-t)) ha
  have h2 := mul_nonneg (sq_nonneg (t-a)) hb
  have h3 := mul_nonneg (mul_nonneg (sub_nonneg.mpr htb) (sub_nonneg.mpr hat)) hm
  unfold f at *
  linarith

theorem middle {l h c b t : ℚ} (ht : 0 ≤ t) (htb : t ≤ b) (hb : 0 < b)
    (hc : 0 ≤ c) (h1 : 0 ≤ f l h c b) (h2 : 0 ≤ l - b^2*c) :
    0 ≤ f l h c t := by
  apply nonneg_of_mul_nonneg_right _ hb
  have h3 := mul_nonneg (sub_nonneg.mpr htb) h2
  have h4 := mul_nonneg (sq_nonneg (b-t)) (mul_nonneg hb.le hc)
  have h5 := mul_nonneg ht h1
  unfold f at *
  linarith

theorem small {l h c x t : ℚ} (hc : 7/10 ≤ c)
    (hl : 7/40*x^2 ≤ l-t*(h-7/10*x)) : 0 ≤ f l h c t := by
  unfold f
  linarith [mul_le_mul_of_nonneg_left hc (sq_nonneg t), sq_nonneg (t-x/2)]

abbrev lo : ℚ := 1/120
abbrev hi : ℚ := 1/37

structure Rows (p l h d y : ℚ) : Prop where
  one : 1/3 ≤ p → p ≤ 19/50 → h-7/10*(p-1/3) ≤ 0 →
    0 ≤ l-7/40*(p-1/3)^2
  two : 1/3 ≤ p → p ≤ 19/50 → 0 ≤ h-7/10*(p-1/3) →
    0 ≤ l-7/40*(p-1/3)^2-lo*(h-7/10*(p-1/3))
  three : 1/3 ≤ p → p ≤ 19/50 → 0 ≤ h-7/10*(p-1/3) →
    0 ≤ f l h (7/10+11*(p-1/3)) hi
  four : 1/3 ≤ p → p ≤ 19/50 → 0 ≤ h-7/10*(p-1/3) →
    0 ≤ l-(lo+hi)/2*h+lo*hi*(7/10+11*(p-1/3))
  five : 19/50 ≤ p → p ≤ 21/50 → 0 ≤ f l h (7/10+11*(p-1/3)) hi
  six : 19/50 ≤ p → p ≤ 21/50 → 0 ≤ l-hi^2*(7/10+11*(p-1/3))
  seven : 21/50 ≤ p → p ≤ 13/25 → 0 ≤ f d (6*y) (11*(p-1/3)-4/9) hi
  eight : 21/50 ≤ p → p ≤ 13/25 → 0 ≤ d-hi^2*(11*(p-1/3)-4/9)

theorem Rows.exclude {p l h d y t : ℚ} (rows : Rows p l h d y)
    (hp : 1/3 ≤ p) (hp' : p ≤ 13/25) (ht : 0 < t) (ht' : t ≤ hi)
    (strict : f l h (7/10+11*(p-1/3)) t < 0)
    (integer : f d (6*y) (11*(p-1/3)-4/9) t < 0) : False := by
  have hc : 7/10 ≤ 7/10+11*(p-1/3) := by linarith
  rcases le_total p (19/50) with h1|h1
  · apply strict.not_ge
    rcases le_total (h-7/10*(p-1/3)) 0 with hu|hu
    · exact small (x := p-1/3) hc (by linarith [rows.one hp h1 hu, mul_nonpos_of_nonneg_of_nonpos ht.le hu])
    have ha := rows.two hp h1 hu
    rcases le_total t lo with h2|h2
    · exact small (x := p-1/3) hc (by linarith [mul_le_mul_of_nonneg_right h2 hu])
    exact between (by norm_num [lo,hi]) h2 ht' (small (x := p-1/3) hc (by linarith))
      (rows.three hp h1 hu) (rows.four hp h1 hu)
  rcases le_total p (21/50) with h2|h2
  · exact strict.not_ge (middle ht.le ht' (by norm_num [hi]) (by linarith)
      (rows.five h1 h2) (rows.six h1 h2))
  exact integer.not_ge (middle ht.le ht' (by norm_num [hi]) (by linarith)
    (rows.seven h2 hp') (rows.eight h2 hp'))
end Myers.Three
