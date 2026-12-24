module

public import OddHulls.D.Stars
public import OddHulls.C.TriArea

/-! Triangles stay below `T(n)` for `n ≥ 15`: the general triangle estimate for `n ≥ 19`, and for `15 ≤ n ≤ 18` an
estimate that uses that all directions are multiples of `t`. -/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace OddHulls.D
open Real
open Chains (ang rad)
open EvenHulls (det dot)
open OddHulls.C (len_sq triangle_bound)

/-- Weight of a pair of directions `d t` apart. -/
def pairW (d : ℤ) : ℝ := |sin (d * ang 5)| - 0.4 - 0.2 * cos (d * ang 5)

theorem pairW_le (d : ℤ) : pairW d ≤ 0.613 ∧ (d % 5 = 0 ∨ d % 5 = 1 ∨ d % 5 = 4 → pairW d ≤ 0.35) := by
  have h1 := abs_sin_le (2 * d); have h2 := abs_cos_le (2 * d)
  rw [show ((2 * d : ℤ) : ℝ) * (ang 5 / 2) = d * ang 5 by push_cast; ring] at h1 h2
  have h3 := (abs_le.1 h2).1
  have hd : d = d % 5 + 5 * (d / 5) := by omega
  have e1 : sn (2 * d) = sn (2 * (d % 5)) := by
    conv_lhs => rw [hd, show 2 * (d % 5 + 5 * (d / 5)) = 2 * (d % 5) + 10 * (d / 5) by ring, sn_mod]
  have e2 : sn (2 * d + 5) = sn (2 * (d % 5) + 5) := by
    conv_lhs => rw [hd, show 2 * (d % 5 + 5 * (d / 5)) + 5 = 2 * (d % 5) + 5 + 10 * (d / 5) by ring, sn_mod]
  rw [e1] at h1; rw [e2] at h3
  have h0 : d % 5 = 0 ∨ d % 5 = 1 ∨ d % 5 = 2 ∨ d % 5 = 3 ∨ d % 5 = 4 := by omega
  unfold pairW
  rcases h0 with h | h | h | h | h <;> rw [h] at h1 h3 ⊢ <;> norm_num [sn] at h1 h3 ⊢ <;> (try rw [h1, abs_zero]) <;> (try constructor) <;> linarith

theorem quad {a b c x y z : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hx : x ≤ 0.35) (hy : y ≤ 0.613) (hz : z ≤ 0.613) :
    a * b * x + b * c * y + c * a * z ≤ 0.179 * (a + b + c) ^ 2 := by
  have h1 := mul_le_mul_of_nonneg_left hx (mul_nonneg ha hb)
  have h2 := mul_le_mul_of_nonneg_left hy (mul_nonneg hb hc)
  have h3 := mul_le_mul_of_nonneg_left hz (mul_nonneg hc ha)
  nlinarith [sq_nonneg (a - b), sq_nonneg (c - 0.7135 * (a + b)), sq_nonneg (a + b)]

theorem triangle_fine {W X : ℝ} (h : Triangle 5 (1 / 2) N5 ⊤ W X) : X ≤ 0.379 * W ^ 2 + 7.5 * β5 ^ 2 := by
  obtain ⟨a, b, c, i, j, l, -, -, -, ha, hb, hc, hs, hX⟩ := h
  dsimp only [N5] at hX
  change X ≤ _ + β5 * _ + β5 * _ + β5 * _ at hX
  have am : ∀ u : Point, β5 * len u ≤ 0.1 * len u ^ 2 + 2.5 * β5 ^ 2 := fun u => by nlinarith [sq_nonneg (len u - 5 * β5)]
  have sq1 : ∀ (a b : ℝ) (i j : ℤ), len (a • ray 5 (1 / 2) i - b • ray 5 (1 / 2) j) ^ 2 =
      a ^ 2 + b ^ 2 - 2 * a * b * cos ((i - j : ℤ) * ang 5) := fun a b i j => by
    have h1 := cos_sq_add_sin_sq (((i : ℝ) + 1 / 2) * ang 5); have h2 := cos_sq_add_sin_sq (((j : ℝ) + 1 / 2) * ang 5)
    rw [len_sq, show ((i - j : ℤ) : ℝ) * ang 5 = ((i : ℝ) + 1 / 2) * ang 5 - ((j : ℝ) + 1 / 2) * ang 5 by push_cast; ring, cos_sub]
    simp only [ray, unit, Prod.fst_sub, Prod.snd_sub, Prod.smul_mk, smul_eq_mul]
    linear_combination a ^ 2 * h1 + b ^ 2 * h2
  have dt : ∀ (a b : ℝ) (i j : ℤ), 0 ≤ a → 0 ≤ b → |det (a • ray 5 (1 / 2) i) (b • ray 5 (1 / 2) j)| =
      a * b * |sin ((i - j : ℤ) * ang 5)| := fun a b i j ha hb => by
    rw [show det (a • ray 5 (1 / 2) i) (b • ray 5 (1 / 2) j) = a * b * det (ray 5 (1 / 2) i) (ray 5 (1 / 2) j) by
      simp [det]; ring, ray, ray, det_unit, abs_mul, abs_of_nonneg (mul_nonneg ha hb), ← abs_neg (sin _), ← sin_neg]
    congr 3; push_cast; ring
  set x := a • ray 5 (1 / 2) i; set y := b • ray 5 (1 / 2) j; set z := c • ray 5 (1 / 2) l
  have hd : |det (x - y) (y - z)| ≤ |det x y| + |det y z| + |det z x| := by
    rw [show det (x - y) (y - z) = det x y + det y z + det z x by simp only [det, Prod.fst_sub, Prod.snd_sub]; ring]
    exact abs_add_three _ _ _
  rw [dt a b i j ha hb, dt b c j l hb hc, dt c a l i hc ha] at hd
  have a1 := am (x - y); have a2 := am (y - z); have a3 := am (z - x)
  rw [sq1] at a1 a2 a3
  have p1 := pairW_le (i - j); have p2 := pairW_le (j - l); have p3 := pairW_le (l - i)
  have key : a * b * pairW (i - j) + b * c * pairW (j - l) + c * a * pairW (l - i) ≤ 0.179 * W ^ 2 := by
    rw [← hs]
    have h0 : ((i - j) % 5 = 0 ∨ (i - j) % 5 = 1 ∨ (i - j) % 5 = 4) ∨ ((j - l) % 5 = 0 ∨ (j - l) % 5 = 1 ∨ (j - l) % 5 = 4) ∨
        ((l - i) % 5 = 0 ∨ (l - i) % 5 = 1 ∨ (l - i) % 5 = 4) := by omega
    rcases h0 with h | h | h
    · exact quad ha hb hc (p1.2 h) p2.1 p3.1
    · have := quad hb hc ha (p2.2 h) p3.1 p1.1; linarith
    · have := quad hc ha hb (p3.2 h) p1.1 p2.1; linarith
  simp only [pairW] at key
  have e : W ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 + 2 * (a * b + b * c + c * a) := by rw [← hs]; ring
  linarith

theorem triangle_coarse {W X : ℝ} (hW : 3 * β5 ≤ W) (h : Triangle 5 (1 / 2) N5 ⊤ W X) :
    X ≤ 0.2886752 * W ^ 2 + 2.676192 * W := by
  have hb := β5_bd
  have h1 := triangle_bound (β := β5) (by linarith) hW h
  have s3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have s0 : 0 < √3 := by positivity
  have s1 : √3 ≤ 1.7320509 := by nlinarith
  have h2 : W ^ 2 / (2 * √3) ≤ 0.2886752 * W ^ 2 := by
    rw [show W ^ 2 / (2 * √3) = √3 / 6 * W ^ 2 by field_simp; linear_combination (-2 * W ^ 2) * s3]
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg W)
  have h3 : √3 * β5 ≤ 1.7320509 * 1.545086 := mul_le_mul s1 hb.2 (by linarith) (by norm_num)
  have h4 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ W by linarith)
  linarith

theorem five_big {m : ℕ} (hm : 14 ≤ m) : 44 ≤ five (m + 1) := by
  obtain ⟨r, hr, w, hw⟩ := row_of hm
  have h1 : 75 ≤ r.2.1 := (show ∀ r ∈ table, 75 ≤ r.2.1 by decide) r hr
  have h1 : (75 : ℝ) ≤ r.2.1 := by exact_mod_cast h1
  have b1 := co_bd; have b2 := sin5_bd
  rw [hw, five_table hr w, sin25]
  have h2 : (75 : ℝ) ≤ r.2.1 + r.2.2.2.1 * w + 15 * (w : ℝ) ^ 2 := by
    have : (0 : ℝ) ≤ r.2.2.2.1 * w + 15 * (w : ℝ) ^ 2 := by positivity
    linarith
  have h3 := mul_le_mul h2 b2.1.le (by norm_num) (by linarith)
  have h4 : (0 : ℝ) ≤ (r.2.2.1 + r.2.2.2.2 * w + 20 * (w : ℝ) ^ 2) * co 5 := mul_nonneg (by positivity) (by linarith)
  norm_num at h3; linarith

theorem triangle_lt {m : ℕ} {W X : ℝ} (hm : 14 ≤ m) (hW : W ≤ co 5 * m - 0.286)
    (h : Triangle 5 (1 / 2) N5 ⊤ W (X - discConst 5 (si 5 / 2))) : X ≤ five (m + 1) := by
  have hC := disc_bd; have b1 := co_bd; have b2 := sin5_bd; have hb := β5_bd
  have W0 : 0 ≤ W := by obtain ⟨a, b, c, i, j, l, -, -, -, ha, hb, hc, hs, -⟩ := h; linarith
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hW1 : W ≤ 0.951056517 * m - 0.286 := by
    have := mul_le_mul_of_nonneg_right b1.2.le hm0; linarith
  rcases Nat.lt_or_ge m 18 with h18 | h18
  · have h1 := triangle_fine h
    have h2 : β5 ^ 2 ≤ 1.545086 ^ 2 := pow_le_pow_left₀ (by linarith) hb.2 2
    have fin : ∀ r ∈ table, r.1 = m + 1 → 0.379 * (0.951056517 * m - 0.286) ^ 2 + 7.5 * 1.545086 ^ 2 + 3.565802 ≤
        (r.2.1 : ℝ) * 0.587785252 + r.2.2.1 * 0.951056516 → X ≤ five (m + 1) := fun r hr e h3 => by
      have h4 := five_table hr 0
      rw [sin25] at h4; simp only [mul_zero, add_zero, Nat.cast_zero] at h4
      norm_num at h4
      rw [← e, h4]
      have h5 := pow_le_pow_left₀ W0 hW1 2
      have := mul_le_mul_of_nonneg_left b2.1.le (Nat.cast_nonneg (α := ℝ) r.2.1)
      have := mul_le_mul_of_nonneg_left b1.1.le (Nat.cast_nonneg (α := ℝ) r.2.2.1)
      linarith
    interval_cases m
    · exact fin (15, 75, 45, 68, 64) (by simp [table]) rfl (by norm_num)
    · exact fin (16, 82, 51, 72, 66) (by simp [table]) rfl (by norm_num)
    · exact fin (17, 88, 59, 74, 72) (by simp [table]) rfl (by norm_num)
    · exact fin (18, 98, 64, 78, 74) (by simp [table]) rfl (by norm_num)
  · by_cases hW3 : 3 * β5 ≤ W
    swap
    · -- a very small triangle
      have h1 := triangle_fine h
      have h2 : β5 ^ 2 ≤ 1.545086 ^ 2 := pow_le_pow_left₀ (by linarith) hb.2 2
      have h3 : W ^ 2 ≤ (3 * 1.545086) ^ 2 := pow_le_pow_left₀ W0 (by linarith) 2
      have h4 := five_big hm
      norm_num at h2 h3; linarith
    have h1 := triangle_coarse hW3 h
    have h5 := pow_le_pow_left₀ W0 hW1 2
    have fin : ∀ r ∈ table, ∀ w : ℕ, m + 1 = r.1 + 10 * w →
        0.2886752 * (0.951056517 * (r.1 + 10 * w - 1) - 0.286) ^ 2 + 2.676192 * (0.951056517 * (r.1 + 10 * w - 1) - 0.286) + 3.565802 ≤
        ((r.2.1 : ℝ) + r.2.2.2.1 * w + 15 * w ^ 2) * 0.587785252 + (r.2.2.1 + r.2.2.2.2 * w + 20 * w ^ 2) * 0.951056516 →
        X ≤ five (m + 1) := fun r hr w e h3 => by
      have hm' : (m : ℝ) = r.1 + 10 * w - 1 := by
        have : ((m + 1 : ℕ) : ℝ) = (r.1 + 10 * w : ℕ) := by rw [e]
        push_cast at this; linarith
      rw [e, five_table hr w, sin25]
      rw [hm'] at h5 hW1
      have := mul_le_mul_of_nonneg_left b2.1.le (show (0 : ℝ) ≤ r.2.1 + r.2.2.2.1 * w + 15 * (w : ℝ) ^ 2 by positivity)
      have := mul_le_mul_of_nonneg_left b1.1.le (show (0 : ℝ) ≤ r.2.2.1 + r.2.2.2.2 * w + 20 * (w : ℝ) ^ 2 by positivity)
      linarith
    have low : ∀ w : ℕ, 1 ≤ w → (1 : ℝ) ≤ w ∧ (w : ℝ) ≤ w ^ 2 := fun w hw => by
      have : (1 : ℝ) ≤ w := by exact_mod_cast hw
      exact ⟨this, by nlinarith⟩
    have hi : ∀ w : ℕ, (0 : ℝ) ≤ w ∧ (0 : ℝ) ≤ w ^ 2 := fun w => ⟨by positivity, by positivity⟩
    have : (m + 1) % 10 = 0 ∨ (m + 1) % 10 = 1 ∨ (m + 1) % 10 = 2 ∨ (m + 1) % 10 = 3 ∨ (m + 1) % 10 = 4 ∨ (m + 1) % 10 = 5 ∨
      (m + 1) % 10 = 6 ∨ (m + 1) % 10 = 7 ∨ (m + 1) % 10 = 8 ∨ (m + 1) % 10 = 9 := by omega
    rcases this with h | h | h | h | h | h | h | h | h | h
    · obtain ⟨w, hw⟩ : ∃ w, m + 1 = 20 + 10 * w := ⟨(m + 1 - 20) / 10, by omega⟩
      have := hi w
      refine fin (20, 112, 81, 84, 82) (by simp [table]) w hw ?_; norm_num; linarith
    · obtain ⟨w, hw⟩ : ∃ w, m + 1 = 21 + 10 * w := ⟨(m + 1 - 21) / 10, by omega⟩
      have := hi w
      refine fin (21, 119, 92, 86, 88) (by simp [table]) w hw ?_; norm_num; linarith
    · obtain ⟨w, hw⟩ : ∃ w, m + 1 = 22 + 10 * w := ⟨(m + 1 - 22) / 10, by omega⟩
      have := hi w
      refine fin (22, 128, 99, 90, 90) (by simp [table]) w hw ?_; norm_num; linarith
    · obtain ⟨w, hw⟩ : ∃ w, m + 1 = 23 + 10 * w := ⟨(m + 1 - 23) / 10, by omega⟩
      have := hi w
      refine fin (23, 141, 108, 92, 96) (by simp [table]) w hw ?_; norm_num; linarith
    · obtain ⟨w, hw⟩ : ∃ w, m + 1 = 24 + 10 * w := ⟨(m + 1 - 24) / 10, by omega⟩
      have := hi w
      refine fin (24, 149, 117, 96, 98) (by simp [table]) w hw ?_; norm_num; linarith
    · obtain ⟨w, hw⟩ : ∃ w, m + 1 = 15 + 10 * w := ⟨(m + 1 - 15) / 10, by omega⟩
      have := low w (by omega)
      refine fin (15, 75, 45, 68, 64) (by simp [table]) w hw ?_; norm_num; linarith
    · obtain ⟨w, hw⟩ : ∃ w, m + 1 = 16 + 10 * w := ⟨(m + 1 - 16) / 10, by omega⟩
      have := low w (by omega)
      refine fin (16, 82, 51, 72, 66) (by simp [table]) w hw ?_; norm_num; linarith
    · obtain ⟨w, hw⟩ : ∃ w, m + 1 = 17 + 10 * w := ⟨(m + 1 - 17) / 10, by omega⟩
      have := low w (by omega)
      refine fin (17, 88, 59, 74, 72) (by simp [table]) w hw ?_; norm_num; linarith
    · obtain ⟨w, hw⟩ : ∃ w, m + 1 = 18 + 10 * w := ⟨(m + 1 - 18) / 10, by omega⟩
      have := low w (by omega)
      refine fin (18, 98, 64, 78, 74) (by simp [table]) w hw ?_; norm_num; linarith
    · obtain ⟨w, hw⟩ : ∃ w, m + 1 = 19 + 10 * w := ⟨(m + 1 - 19) / 10, by omega⟩
      have := hi w
      refine fin (19, 106, 73, 80, 80) (by simp [table]) w hw ?_; norm_num; linarith

end OddHulls.D
