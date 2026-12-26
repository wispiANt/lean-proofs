module

public import LST.Knots

@[expose] public section

namespace LST
variable {p z : ℝ} {K s i : ℕ}

theorem pow_loss (hz : 0 < z) (hl : z ≤ 1) (i : ℕ) :
    ((i:ℝ)+1)*z^i*(1-z) ≤ 1-z^(i+1) := by
  induction i with
  | zero => simp
  | succ i ih =>
    push_cast
    have h := mul_le_of_le_one_right (pow_pos hz i).le hl
    have he := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hl))
      (by positivity : (0:ℝ) ≤ i+1)
    rw [pow_succ _ (i+1),pow_succ]
    rw [pow_succ] at ih
    linarith only [he,ih]

namespace Bias
variable (h : Bias p z K s)
include h

theorem ratio_scale (hi : i ≤ s) :
    z*((K:ℝ)+i+1)*(bRatio K i - cRatio z K s i) ≤ ((i:ℝ)+1)*(1-z) ∧
    z*(1-cRatio z K s i) ≤ ((1+z)/2)*(1-bRatio K i) := by
  have hz := h.zpos
  have hk : i+1 ≤ K := by have := h.gap; omega
  unfold bRatio cRatio
  rw [Nat.cast_sub hi,Nat.cast_sub hk,Nat.cast_add,Nat.cast_one]
  constructor <;> field_simp <;> linarith [h.upper]

theorem root_ratio (hi : i ≤ s) {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (eb : b^2 = bRatio K i) (ec : c^2 = cRatio z K s i) :
    z^(i+1)*z*(1-cRatio z K s i) ≤ (1+z)/2*(1-b)*(1+z*c) := by
  have hz := h.zpos
  have hk : i+2 ≤ K := by have := h.gap; omega
  have hl : b ≤ 1 := by nlinarith [ (b_bounds K i).2 ]
  have hlc : c ≤ b := by nlinarith [h.c_le_b i]
  have hbk : 1 ≤ ((K:ℝ)+i+1)*(b+c) := by
    have e : ((K:ℝ)+i+1)*b^2 = (↑(K-(i+1)) : ℝ) := by
      rw [eb,bRatio]
      field_simp
    have hn : (1:ℝ) ≤ ↑(K-(i+1)) := by exact_mod_cast (show 1 ≤ K-(i+1) by omega)
    exact hn.trans (e.ge.trans (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)))
  have aux : z*(b-c) ≤ ((i:ℝ)+1)*(1-z) := by
    have hmul := mul_le_mul_of_nonneg_left hbk (mul_nonneg hz.le (sub_nonneg.mpr hlc))
    have he := (h.ratio_scale hi).1
    rw [← eb,← ec] at he
    linarith only [hmul,he]
  have step : z^(i+1)*(1+b) ≤ 1+z*c := by
    have h1 := mul_le_mul_of_nonneg_left aux (pow_pos hz i).le
    have h2 := mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left hz.le (pow_le_one₀ hz.le h.zlt.le (n := i))) hc
    have h3 := pow_loss hz h.zlt.le i
    rw [pow_succ] at h3 ⊢
    linarith only [h1,h2,h3]
  have hm := mul_le_mul_of_nonneg_left (h.ratio_scale hi).2 (pow_pos hz (i+1)).le
  rw [← eb] at hm
  have hstep := mul_le_mul_of_nonneg_left step
    (mul_nonneg (by positivity : 0 ≤ (1+z)/2) (sub_nonneg.mpr hl))
  linarith only [hm,hstep]
end Bias

/-- A single step of the comparison of successive square-root differences.
All root variables are nonnegative. -/
theorem root_step {a a' l q b c κ : ℝ}
    (hz : 0 < z) (hk : 0 < κ) (hl : 0 ≤ l) (hlq : l ≤ q) (hc : 0 ≤ c)
    (hb : b ≤ 1) (hcl : c^2 ≤ 1)
    (ha : κ*z^i*l ≤ a) (ha' : κ*z^(i+1)*(l*c) ≤ a')
    (he : a^2 - a'^2 = κ*(z^2)^(i+1)*l^2*(1-c^2))
    (hs : z^(i+1)*z*(1-c^2) ≤ (1+z)/2*(1-b)*(1+z*c)) :
    a-a' ≤ (1+z)/2*(q-q*b) := by
  have ha0 : 0 ≤ a := le_trans (by positivity) ha
  have ha1 : 0 ≤ a' := le_trans (by positivity) ha'
  have hdiff : 0 ≤ a-a' := by
    have := sub_nonneg.mpr hcl
    have hh : 0 ≤ a^2-a'^2 := he.symm ▸ (by positivity : 0 ≤ κ*(z^2)^(i+1)*l^2*(1-c^2))
    nlinarith
  have hr : 0 ≤ (1+z)/2*(1-b) := mul_nonneg (by positivity) (sub_nonneg.mpr hb)
  rcases hl.eq_or_lt with e|e
  · rw [← e] at he hlq
    have eq : a = a' := by nlinarith
    linarith only [eq,mul_nonneg hr hlq]
  have lower : κ*z^i*l*(1+z*c) ≤ a+a' := by
    rw [pow_succ] at ha'
    linarith only [ha,ha']
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < κ*z^i*l*(1+z*c))).mp
  have hh := mul_le_mul_of_nonneg_right lower hdiff
  have h1 := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ κ*z^i*l^2)
  have h2 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hlq hr) (by positivity : 0 ≤ κ*z^i*l*(1+z*c))
  rw [← pow_mul, mul_comm 2 (i+1), pow_mul, pow_succ z i] at he
  rw [pow_succ z i] at h1
  linarith only [hh,he,h1,h2]
end LST
