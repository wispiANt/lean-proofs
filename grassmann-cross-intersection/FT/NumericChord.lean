module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! Relative losses in the rectangular projection. We enlarge the cap to
`max 2 √(q^h - 1)`, which only increases the required loss. The chord
argument uses convexity of the two exponentials separately. -/

noncomputable section
namespace FT.Numeric
open Real

def slope (h : ℕ) : ℝ :=
  if h ≤ 2 then 3/5 else if h = 3 then 3/10 else (1/5) * (3/4)^(h-4)

theorem slope_pos (h : ℕ) : 0 < slope h := by
  unfold slope
  split_ifs <;> positivity

private theorem exp_segment {r : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ 1-r) (x : ℝ) :
    exp (r*x) ≤ r * exp x + (1-r) := by
  have H (y : ℝ) : (y-r*x+1) * exp (r*x) ≤ exp y := by
    have ht := mul_le_mul_of_nonneg_right (add_one_le_exp (y-r*x)) (exp_pos (r*x)).le
    rwa [← exp_add, sub_add_cancel] at ht
  have h0 := H 0
  rw [exp_zero] at h0
  linarith only [mul_le_mul_of_nonneg_left (H x) hr, mul_le_mul_of_nonneg_left h0 hs]

private theorem exp_chord {a b x v : ℝ}
    (hb : 0 < b) (hv : 1 < v) (hx : 1 ≤ x) (hxv : x ≤ v)
    (he : b * exp (-a * log v) + v ≤ b + 1) :
    b * exp (-a * log x) + x ≤ b + 1 := by
  have hp := log_pos hv
  have hx' : 0 < x := by linarith
  have hv' : 0 < v := by linarith
  let r := log x / log v
  have hr : 0 ≤ r := div_nonneg (log_nonneg hx) hp.le
  have hs : 0 ≤ 1 - r := sub_nonneg.mpr
    ((div_le_one hp).mpr (log_le_log hx' hxv))
  have h1 := exp_segment hr hs (-a * log v)
  have h2 := exp_segment hr hs (log v)
  have hr' : r * log v = log x := div_mul_cancel₀ _ hp.ne'
  rw [show r * (-a * log v) = -a * log x by rw [← hr']; ring] at h1
  rw [hr', exp_log hx', exp_log hv'] at h2
  linarith only [mul_le_mul_of_nonneg_left h1 hb.le, h2,
    mul_le_mul_of_nonneg_left he hr]

private theorem sqrt_growth {q : ℝ} (hq : 2 ≤ q) (h : ℕ) (hh : 4 ≤ h) :
    245/64 ≤ (3/4 : ℝ)^(h-4) * √(q^h - 1) := by
  induction h, hh using Nat.le_induction with
  | base =>
    have h4 : (2:ℝ)^4 ≤ q^4 := pow_le_pow_left₀ (by norm_num) hq _
    have ht : (0:ℝ) ≤ q^4 - 1 := by linarith
    norm_num
    nlinarith [sq_sqrt ht, sqrt_nonneg (q^4 - 1)]
  | succ h hh ih =>
    have hq' : 1 ≤ q := by linarith
    have hp := one_le_pow₀ hq' (n := h)
    have hp' := one_le_pow₀ hq' (n := h+1)
    have hstep : √(q^h - 1) ≤ (3/4) * √(q^(h+1) - 1) := by
      have hpow : 2 * q^h ≤ q^(h+1) := by
        rw [pow_succ, mul_comm]; exact mul_le_mul_of_nonneg_left hq (by linarith)
      nlinarith [sq_sqrt (sub_nonneg.mpr hp), sq_sqrt (sub_nonneg.mpr hp'),
        sqrt_nonneg (q^(h+1)-1), sqrt_nonneg (q^h-1)]
    rw [show h + 1 - 4 = h - 4 + 1 by omega, pow_succ, mul_assoc]
    exact ih.trans (mul_le_mul_of_nonneg_left hstep (by positivity))

/-- Use the rational lower comparison `(49/47)^64 < 15` and the logarithm's
tangent at one to avoid a numerical evaluation of the logarithm. -/
private theorem log_lower {v : ℝ} (hv : 0 < v) (h : 15 ≤ v^2) :
    64/49 ≤ log v := by
  have h' : ((49/47:ℝ)^32)^2 ≤ v^2 := by
    exact le_trans (by norm_num : ((49/47:ℝ)^32)^2 ≤ 15) h
  have hv' : (49/47:ℝ)^32 ≤ v := by nlinarith
  have h1 := log_le_log (by positivity) hv'
  rw [log_pow] at h1
  have h2 := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (49/47)⁻¹)
  rw [log_inv] at h2
  norm_num at h1 h2
  linarith

private theorem endpoint {q : ℝ} (hq : 2 ≤ q) {h : ℕ} (hh : 2 ≤ h)
    {v : ℝ} (hv : v = max 2 √(q^h - 1)) :
    (q^h - 1) * exp (-slope h * log v) + v ≤ (q^h - 1) + 1 := by
  let b := q^h - 1
  have hb : 3 ≤ b := by
    have h1 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hq h
    have h2 : (2:ℝ)^2 ≤ 2^h := pow_le_pow_right₀ (by norm_num) hh
    unfold b
    linarith
  have hb' : 0 < b := by linarith
  have hv2 : 2 ≤ v := by rw [hv]; exact le_max_left _ _
  have hv' : 0 < v := by linarith
  have hs := sq_sqrt hb'.le
  have hne : b * exp (-slope h * log v) ≤ b - (v - 1) := by
    rcases hh.eq_or_lt with he | he
    · subst h
      have hbd : 3 * (v - 1) ≤ b := by
        rw [hv, max_def]
        split
        · change 3 * (√b - 1) ≤ b
          nlinarith [sq_nonneg (√b - 2)]
        · linarith
      have ht := log_le_log (by norm_num : (0:ℝ) < (3/2)^5)
        (show (3/2:ℝ)^5 ≤ v^3 by
          exact le_trans (by norm_num : (3/2:ℝ)^5 ≤ 2^3)
            (pow_le_pow_left₀ (by norm_num) hv2 _))
      rw [log_pow, log_pow] at ht
      have he' : exp (-slope 2 * log v) ≤ 2/3 := by
        rw [← le_log_iff_exp_le (by norm_num : (0:ℝ) < 2/3),
            show (2/3:ℝ) = (3/2:ℝ)⁻¹ by norm_num, log_inv]
        norm_num [slope] at ht ⊢
        linarith
      linarith [mul_le_mul_of_nonneg_left he' hb'.le]
    · have hb7 : 7 ≤ b := by
        have h1 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hq h
        have h2 : (2:ℝ)^3 ≤ 2^h := pow_le_pow_right₀ (by norm_num) he
        unfold b; linarith
      have hsq : v = √b := hv.trans (max_eq_right (by nlinarith [sqrt_nonneg b]))
      have hvb : v^2 = b := by rw [hsq, hs]
      by_cases he3 : h = 3
      · subst h
        have ht := log_le_log (by norm_num : (0:ℝ) < (4/3)^20)
          (show (4/3:ℝ)^20 ≤ (v^2)^3 by
            exact le_trans (by norm_num : (4/3:ℝ)^20 ≤ 7^3)
              (pow_le_pow_left₀ (by norm_num) (by linarith) _))
        rw [log_pow, log_pow, log_pow] at ht
        have he' : exp (-slope 3 * log v) ≤ 3/4 := by
          rw [← le_log_iff_exp_le (by norm_num : (0:ℝ) < 3/4),
              show (3/4:ℝ) = (4/3:ℝ)⁻¹ by norm_num, log_inv]
          norm_num [slope] at ht ⊢
          linarith
        nlinarith [mul_le_mul_of_nonneg_left he' hb'.le, sq_nonneg (v-2)]
      · have hh4 : 4 ≤ h := by omega
        have hb15 : 15 ≤ b := by
          have h1 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hq h
          have h2 : (2:ℝ)^4 ≤ 2^h := pow_le_pow_right₀ (by norm_num) hh4
          unfold b; linarith
        have hg := sqrt_growth hq h hh4
        rw [← show v = √(q^h - 1) from hsq] at hg
        have hlg := log_lower hv' (by linarith)
        have hw : 1 ≤ v * (slope h * log v) := by
          rw [slope, ite_eq_right (by omega), ite_eq_right he3]
          linarith only [mul_le_mul hg hlg (by norm_num) (by positivity)]
        have hden : 0 < b - (v - 1) := by nlinarith [sq_nonneg (v - 1)]
        have h0 : (v - 1) / (b - (v - 1)) ≤ 1 / v := by
          rw [div_le_div_iff₀ hden hv']; linarith
        have h1 : log (b / (b - (v - 1))) ≤ slope h * log v := by
          refine (log_le_sub_one_of_pos (div_pos hb' hden)).trans ?_
          rw [div_sub_one hden.ne', show b - (b - (v - 1)) = v - 1 by ring]
          exact h0.trans ((div_le_iff₀' hv').mpr hw)
        rw [mul_comm, ← le_div_iff₀ hb', ← le_log_iff_exp_le (div_pos hden hb'),
            ← inv_div, log_inv, neg_mul]
        exact neg_le_neg h1
  change b * _ + v ≤ b + 1
  linarith

theorem relative_log {q y r : ℝ} {h : ℕ} (hq : 2 ≤ q) (hh : 2 ≤ h)
    (hy : 1 ≤ y) (hr : (1 - r) * (q^h - 1) ≤ min y (max 2 √(q^h - 1)) - 1) :
    0 < r ∧ -slope h * log y ≤ log r := by
  let v := max 2 √(q^h-1)
  have hv : 1 < v := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hb : 0 < q^h - 1 := sub_pos.mpr
    (one_lt_pow₀ (by linarith : 1 < q) (by omega : h ≠ 0))
  have hc := exp_chord (a := slope h) hb hv (le_min hy hv.le) (min_le_right _ _) (endpoint hq hh rfl)
  have hm := log_le_log (by exact lt_of_lt_of_le zero_lt_one (le_min hy hv.le)) (min_le_left _ _)
  have ht := exp_le_exp.mpr (mul_le_mul_of_nonpos_left hm (neg_nonpos.mpr (slope_pos h).le))
  have hrr : exp (-slope h * log y) ≤ r := by
    apply le_of_mul_le_mul_left _ hb
    change (1-r)*(q^h-1) ≤ min y v - 1 at hr
    linarith only [hr, hc, mul_le_mul_of_nonneg_left ht hb.le]
  have hp := (exp_pos _).trans_le hrr
  exact ⟨hp, (le_log_iff_exp_le hp).mpr hrr⟩

end FT.Numeric
