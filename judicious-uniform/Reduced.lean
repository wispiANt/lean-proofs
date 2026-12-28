module

public import Price
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

/-! Algebra underlying the free-price bound. No floating point operations. -/
namespace TwoColours.Reduced

/-- Free relaxation from Appendix A, allowing all positive C+T.
Here Y = C+T and X = A-hC. -/
theorem free {u Q h X Y : ℝ} (hu : 0 ≤ u) (hq : 0 ≤ Q) (hh : 0 < h)
    (hx : 0 < X) (hy : 0 < Y) :
    u/(X+h*Y) - Q/Y ≤ (max 0 (Real.sqrt u - Real.sqrt (Q*h)))^2 / X := by
  have hd : 0 < X+h*Y := by positivity
  rcases le_total u (Q*h) with he | he
  · refine le_trans (b := (0:ℝ)) ?_ (by positivity)
    rw [sub_nonpos,div_le_div_iff₀ hd hy]
    linarith only [mul_le_mul_of_nonneg_right he hy.le,mul_nonneg hq hx.le]
  rw [max_eq_right (sub_nonneg.mpr (Real.sqrt_le_sqrt he)),div_sub_div _ _ hd.ne' hy.ne',
    div_le_div_iff₀ (mul_pos hd hy) hx]
  let a := Real.sqrt u
  let b := Real.sqrt (Q*h)
  have ha : a^2 = u := Real.sq_sqrt hu
  have hb : b^2 = Q*h := Real.sq_sqrt (by positivity)
  change (u*Y-(X+h*Y)*Q)*X ≤ (a-b)^2*((X+h*Y)*Y)
  apply (mul_le_mul_iff_right₀ hh).mp
  linarith only [sq_nonneg (b*X-(a-b)*h*Y),
    congrArg (fun z => h*X*Y*z) ha, congrArg (fun z => X^2*z) hb,
    congrArg (fun z => h*X*Y*z) hb]

private lemma support (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    2*t*x-t^2 ≤ (max 0 x)^2 := by
  linarith only [sq_nonneg (max 0 x-t),mul_le_mul_of_nonneg_left (le_max_right 0 x) ht]

/-- The two endpoints of the interval for v = √h suffice.
The coefficient C may have either sign. -/
theorem endpoints {a b A C K l v r : ℝ} (hb : 0 ≤ b) (hk : 0 ≤ K)
    (hl : 0 ≤ l) (hlv : l ≤ v) (hvr : v ≤ r)
    (h1 : (max 0 (a-b*l))^2 ≤ K*(A-C*l^2))
    (h2 : (max 0 (a-b*r))^2 ≤ K*(A-C*r^2)) :
    (max 0 (a-b*v))^2 ≤ K*(A-C*v^2) := by
  rcases le_total C 0 with hc | hc
  · have hm := max_le_max (le_refl (0:ℝ)) (sub_le_sub_left (mul_le_mul_of_nonneg_left hlv hb) a)
    refine (pow_le_pow_left₀ (le_max_left _ _) hm 2).trans (h1.trans ?_)
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left
      (mul_le_mul_of_nonpos_left (pow_le_pow_left₀ hl hlv 2) hc) A) hk
  rcases hlv.eq_or_lt with he | he
  · rwa [← he]
  let t := max 0 (a-b*v)
  have ht : 0 ≤ t := le_max_left _ _
  have ht' : t^2 = 2*t*(a-b*v)-t^2 := by
    unfold t
    rcases le_total 0 (a-b*v) with h | h
    · rw [max_eq_right h]; ring
    · rw [max_eq_left h]; ring
  have hL := (support _ ht).trans h1
  have hR := (support _ ht).trans h2
  change t^2 ≤ _
  rw [ht']
  apply (mul_le_mul_iff_right₀ (sub_pos.mpr (he.trans_le hvr))).mp
  linarith only [mul_le_mul_of_nonneg_left hL (sub_nonneg.mpr hvr),
    mul_le_mul_of_nonneg_left hR (sub_nonneg.mpr hlv),
    mul_nonneg (mul_nonneg hk hc) (mul_nonneg (sub_nonneg.mpr hlv)
      (mul_nonneg (sub_nonneg.mpr hvr) (sub_nonneg.mpr (hlv.trans hvr))))]

/-- A common upper bound at each endpoint gives a harmonic interpolant,
even if obtained on different subdivisions. The numerator may vanish. -/
theorem harmonic {N A B f l r L R : ℝ} (hl : l ≤ f) (hr : f ≤ r) (hlt : l < r)
    (hL : 0 < L) (hR : 0 < R) (ha : 0 < A+B*l) (hb : 0 < A+B*r)
    (h1 : N/(A+B*l) ≤ L) (h2 : N/(A+B*r) ≤ R) :
    N/(A+B*f) ≤ (r-l)/((r-f)/L+(f-l)/R) := by
  have h3 : 0 < A+B*f := by
    rcases le_total 0 B with h | h <;> nlinarith
  have hd : 0 < (r-f)/L+(f-l)/R := by
    rcases hl.eq_or_lt with h | h
    · subst f; simp; exact div_pos (sub_pos.mpr hlt) hL
    · exact add_pos_of_nonneg_of_pos (div_nonneg (sub_nonneg.mpr hr) hL.le)
        (div_pos (sub_pos.mpr h) hR)
  rw [div_le_div_iff₀ h3 hd]
  have h4 := mul_le_mul_of_nonneg_right ((div_le_iff₀ ha).mp h1)
    (div_nonneg (sub_nonneg.mpr hr) hL.le)
  have h5 := mul_le_mul_of_nonneg_right ((div_le_iff₀ hb).mp h2)
    (div_nonneg (sub_nonneg.mpr hl) hR.le)
  field_simp at h4 h5 ⊢
  linarith only [mul_le_mul_of_nonneg_left h4 hR.le,mul_le_mul_of_nonneg_left h5 hL.le]


/-- At the simultaneous origin, positive slack keeps the free bound
small as the lower bound m for Qh tends to one. -/
theorem origin {u Q h W A C ξ z m : ℝ} (hu : u ≤ 1) (hm : m ≤ Q*h)
    (hm' : m ≤ 1) (hz : 0 < z) (hW : z ≤ W) (hξ : 0 < ξ)
    (ha : ξ/z ≤ A-h*C) :
    (max 0 (Real.sqrt u - Real.sqrt (Q*h)))^2 / (W*(A-h*C)) ≤
      (1-Real.sqrt m)^2 / ξ := by
  have hd : ξ ≤ W*(A-h*C) := by
    rw [mul_comm]
    exact ((div_le_iff₀ hz).mp ha).trans
      (mul_le_mul_of_nonneg_left hW ((div_pos hξ hz).le.trans ha))
  have h1 : Real.sqrt u ≤ 1 := by simpa using Real.sqrt_le_sqrt hu
  have h2 : Real.sqrt m ≤ 1 := by simpa using Real.sqrt_le_sqrt hm'
  have h3 := max_le (sub_nonneg.mpr h2) (sub_le_sub h1 (Real.sqrt_le_sqrt hm))
  exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ (le_max_left _ _) h3 2)
    (hξ.le.trans hd)).trans (div_le_div_of_nonneg_left (sq_nonneg _) hξ hd)

end TwoColours.Reduced
