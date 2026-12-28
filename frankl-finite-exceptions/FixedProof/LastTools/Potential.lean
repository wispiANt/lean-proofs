module

public import FixedProof.LastTools.QuantileLaw

@[expose] public section

/-!
# The potential of a chain of bisection intervals

`b` is the distance of the position to the nearer end of an interval of length `l`, and `r = √(b/l)`.
-/

open Finset

namespace LastTools

lemma pot_log {l l' b b' : ℝ} (hl' : 0 < l') (h2 : 3 * l' ≤ 2 * l) (hb' : 0 ≤ b') (hbb : b' ≤ b)
    (hbl : b ≤ l) (hb1 : b = 0 ∨ 1 ≤ b) :
    3 * (√(b / l) / 4) + 115 * Real.log (1 + b') - 5 * √(b' / l') ≤
      115 * Real.log (1 + b) - 5 * √(b / l) := by
  have hl : 0 < l := by linarith
  have hb : 0 ≤ b := hb'.trans hbb
  have hr0 := Real.sqrt_nonneg (b / l)
  have hr0' := Real.sqrt_nonneg (b' / l')
  rcases le_or_gt (0.9 * b) b' with h | h
  · have h3 : Real.log (1 + b') ≤ Real.log (1 + b) := Real.log_le_log (by linarith) (by linarith)
    have h4 : 1.16 * √(b / l) ≤ √(b' / l') := by
      rw [show (1.16 : ℝ) = √(1.16 ^ 2) by rw [Real.sqrt_sq (by norm_num)],
        ← Real.sqrt_mul (by norm_num)]
      refine Real.sqrt_le_sqrt ?_
      rw [← mul_div_assoc, div_le_div_iff₀ hl hl']
      nlinarith [mul_le_mul h h2 (by linarith) hb', mul_nonneg hb hl'.le]
    linarith
  · have hb1 : 1 ≤ b := hb1.resolve_left (by rintro rfl; linarith)
    have hr1 : √(b / l) ≤ 1 := Real.sqrt_le_one.2 ((div_le_one hl).2 hbl)
    have h5 : 1 / 20 ≤ Real.log (1 + b) - Real.log (1 + b') := by
      rw [← Real.log_div (by linarith) (by linarith)]
      have h6 : 20 / 19 ≤ (1 + b) / (1 + b') := by
        rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
      have h7 := Real.log_le_log (by norm_num) h6
      have h8 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 20 / 19 by norm_num)
      norm_num at h8 ⊢; linarith
    linarith

lemma pot_sq {l l' b b' x T2 T2' : ℝ} (hl' : 0 < l') (h1 : l ≤ 3 * l') (h2 : 3 * l' ≤ 2 * l)
    (hbb : b' ≤ b) (hb' : 0 ≤ b') (hT0 : 0 ≤ T2)
    (hT : T2' ≤ 1.1 * (l' / l) * T2 + 66 * (1 + x ^ 2)) :
    √(b' / l') * T2' ≤ 0.9 * √(b / l) * T2 + 116 * √(b / l) * (1 + x ^ 2) := by
  have hl : 0 < l := by linarith
  have hb : 0 ≤ b := hb'.trans hbb
  have hr0 := Real.sqrt_nonneg (b / l)
  have hr0' := Real.sqrt_nonneg (b' / l')
  have e1 : √(b' / l') * (l' / l) ≤ 0.818 * √(b / l) := by
    rw [show (0.818 : ℝ) = √(0.818 ^ 2) by rw [Real.sqrt_sq (by norm_num)],
      ← Real.sqrt_mul (by norm_num), ← Real.sqrt_sq (by positivity : 0 ≤ l' / l), ← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    rw [show b' / l' * (l' / l) ^ 2 = b' * l' / l / l by field_simp, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ hl.le
    rw [div_le_iff₀ hl]
    nlinarith [mul_le_mul hbb (by linarith : l' ≤ 2 / 3 * l) hl'.le hb, mul_nonneg hb hl.le]
  have e2 : √(b' / l') ≤ 1.75 * √(b / l) := by
    rw [show (1.75 : ℝ) = √(1.75 ^ 2) by rw [Real.sqrt_sq (by norm_num)],
      ← Real.sqrt_mul (by norm_num)]
    refine Real.sqrt_le_sqrt ?_
    rw [← mul_div_assoc, div_le_div_iff₀ hl' hl]
    nlinarith [mul_le_mul hbb h1 hl.le hb, mul_nonneg hb hl'.le]
  have hx := sq_nonneg x
  have e3 := mul_le_mul_of_nonneg_left hT hr0'
  have e4 := mul_le_mul_of_nonneg_right e1 hT0
  have e5 := mul_le_mul_of_nonneg_right e2 (by linarith : 0 ≤ 1 + x ^ 2)
  have e6 := mul_nonneg hr0 hT0
  have e7 := mul_nonneg hr0 (by linarith : 0 ≤ 1 + x ^ 2)
  nlinarith

/-- One bisection step does not increase the potential, up to a multiple of `1 + x²` with a compensated mean. -/
lemma pot_step {l l' b b' x T2 T2' te C c : ℝ} (hl' : 0 < l') (h1 : l ≤ 3 * l') (h2 : 3 * l' ≤ 2 * l)
    (hb' : 0 ≤ b') (hbb : b' ≤ b) (hbl : b ≤ l) (hb1 : b = 0 ∨ 1 ≤ b) (hT0 : 0 ≤ T2)
    (hT : T2' ≤ 1.1 * (l' / l) * T2 + 66 * (1 + x ^ 2)) (hte : te ≤ 2 * √(b / l))
    (hc : 0 < c) (hC : 0 < C) (hcC : c * (2322 * C) = 1 / 4) :
    c * (te * (C * (1 + x ^ 2 + T2))) +
      (c * (20 * C) * (√(b' / l') * T2') + 115 * Real.log (1 + b') - 5 * √(b' / l')) ≤
    (c * (20 * C) * (√(b / l) * T2) + 115 * Real.log (1 + b) - 5 * √(b / l)) - 3 * (√(b / l) / 4) +
      √(b / l) / 4 * (1 + x ^ 2) := by
  have g1 := pot_log hl' h2 hb' hbb hbl hb1
  have g2 := pot_sq hl' h1 h2 hbb hb' hT0 hT
  have hx := sq_nonneg x
  have g3 : te * (C * (1 + x ^ 2 + T2)) ≤ 2 * √(b / l) * (C * (1 + x ^ 2 + T2)) :=
    mul_le_mul_of_nonneg_right hte (by positivity)
  have g4 := mul_le_mul_of_nonneg_left g3 hc.le
  have g5 := mul_le_mul_of_nonneg_left g2 (by positivity : 0 ≤ c * (20 * C))
  have g6 : c * (2322 * C) * (√(b / l) * (1 + x ^ 2)) = 1 / 4 * (√(b / l) * (1 + x ^ 2)) := by rw [hcC]
  linarith

/-- Distance to the nearer end. -/
def bd (l i : ℕ) : ℕ := min i (l - i)

lemma tent_le {l i : ℕ} (hl : 2 ≤ l) (hi : i ≤ l) : tent l i ≤ 2 * √((bd l i : ℝ) / l) := by
  have hl0 : (0 : ℝ) < l := by exact_mod_cast (by omega : 0 < l)
  have key : tent l i ≤ 1 ∧ tent l i ≤ 3 * ((bd l i : ℝ) / l) := by
    unfold tent
    split_ifs with h
    · have h1 : bd l i = i := by unfold bd; omega
      have h2 : (0 : ℝ) < (l / 2 : ℕ) := by exact_mod_cast (by omega : 0 < l / 2)
      have h3 : (l : ℝ) ≤ 3 * (l / 2 : ℕ) := by exact_mod_cast (by omega : l ≤ 3 * (l / 2))
      have h4 : (i : ℝ) ≤ (l / 2 : ℕ) := by exact_mod_cast h
      refine ⟨(div_le_one h2).2 h4, ?_⟩
      rw [h1, ← mul_div_assoc, div_le_div_iff₀ h2 hl0]
      nlinarith [mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
    · have h1 : bd l i = l - i := by unfold bd; omega
      have h3 : (3 : ℝ) * (l / 2 : ℕ) ≤ 2 * l := by exact_mod_cast (by omega : 3 * (l / 2) ≤ 2 * l)
      have h4 : ((l / 2 : ℕ) : ℝ) ≤ i := by exact_mod_cast (by omega : l / 2 ≤ i)
      have h5 : (i : ℝ) ≤ l := by exact_mod_cast hi
      have h2 : (0 : ℝ) < l - (l / 2 : ℕ) := by linarith
      refine ⟨(div_le_one h2).2 (by linarith), ?_⟩
      rw [h1, Nat.cast_sub hi, ← mul_div_assoc, div_le_div_iff₀ h2 hl0]
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ l - i) (by linarith : (0 : ℝ) ≤ 2 * l - 3 * (l / 2 : ℕ))]
  have h0 : 0 ≤ (bd l i : ℝ) / l := by positivity
  have h1 := Real.sq_sqrt h0
  have h2 := Real.sqrt_nonneg ((bd l i : ℝ) / l)
  rcases le_total (1 / 2) √((bd l i : ℝ) / l) with h | h
  · linarith [key.1]
  · nlinarith [key.2]

/-- Transfer of the count error to a child interval. -/
lemma child_sq {l l' k k' p u y : ℝ} (hl : 0 < l) (hl' : 0 < l') (h1 : l ≤ 3 * l')
    (hk : k' - l' * (k / l) = u) (hu : u ^ 2 ≤ 2 * l * y) :
    (k' - l' * p) ^ 2 / l' ≤ 1.1 * (l' / l) * ((k - l * p) ^ 2 / l) + 66 * y := by
  have hy : 0 ≤ y := by
    have := (sq_nonneg u).trans hu
    by_contra hc
    nlinarith
  have e : k' - l' * p = l' / l * (k - l * p) + u := by rw [← hk]; field_simp; ring
  have h2 : (k' - l' * p) ^ 2 ≤ 1.1 * (l' / l * (k - l * p)) ^ 2 + 11 * u ^ 2 := by
    rw [e]; nlinarith [sq_nonneg (l' / l * (k - l * p) - 10 * u)]
  rw [div_le_iff₀ hl']
  have h3 : 11 * u ^ 2 ≤ 66 * y * l' := by
    have := mul_le_mul_of_nonneg_right h1 hy
    linarith
  have h4 : (1.1 * (l' / l) * ((k - l * p) ^ 2 / l) + 66 * y) * l' =
      1.1 * (l' / l * (k - l * p)) ^ 2 + 66 * y * l' := by field_simp
  rw [h4]; linarith

/-- The potential. -/
noncomputable def pot (C c p : ℝ) (l k i : ℕ) : ℝ :=
  c * (20 * C) * (√((bd l i : ℝ) / l) * ((k - l * p) ^ 2 / l)) + 115 * Real.log (1 + bd l i) -
    5 * √((bd l i : ℝ) / l)

/-- One step of the bisection, both children. -/
theorem pot_child {C c p : ℝ} (hc : 0 < c) (hC : 0 < C) (hcC : c * (2322 * C) = 1 / 4)
    {l k i : ℕ} (hl : 2 ≤ l) (hk : k ≤ l) (hi : i ≤ l) (x : ℝ) :
    c * (tent l i * (C * (1 + x ^ 2 + (k - l * p) ^ 2 / l))) +
      (if i ≤ l / 2 then pot C c p (l / 2) (qsplit l k x) i
        else pot C c p (l - l / 2) (k - qsplit l k x) (i - l / 2)) ≤
    pot C c p l k i - 3 * (√((bd l i : ℝ) / l) / 4) + √((bd l i : ℝ) / l) / 4 * (1 + x ^ 2) := by
  have hl0 : (0 : ℝ) < l := by exact_mod_cast (by omega : 0 < l)
  have hdev : ((qsplit l k x : ℝ) - (l / 2 : ℕ) * (k / l)) ^ 2 ≤ 2 * l * (1 + x ^ 2) :=
    qhyp_dev (by omega) hk (Nat.div_le_self l 2) x
  obtain ⟨a1, a2, a3⟩ := qsplit_support hk x
  have hte := tent_le hl hi
  have hbl : (bd l i : ℝ) ≤ l := by exact_mod_cast (by unfold bd; omega : bd l i ≤ l)
  have hb1 : (bd l i : ℝ) = 0 ∨ 1 ≤ (bd l i : ℝ) := by
    rcases Nat.eq_zero_or_pos (bd l i) with h | h
    · left; rw [h, Nat.cast_zero]
    · right; exact_mod_cast h
  have hT0 : 0 ≤ ((k : ℝ) - l * p) ^ 2 / l := by positivity
  split_ifs with h
  · have h0 : (0 : ℝ) < (l / 2 : ℕ) := by exact_mod_cast (by omega : 0 < l / 2)
    have h1 : (l : ℝ) ≤ 3 * (l / 2 : ℕ) := by exact_mod_cast (by omega : l ≤ 3 * (l / 2))
    have h2 : (3 : ℝ) * (l / 2 : ℕ) ≤ 2 * l := by exact_mod_cast (by omega : 3 * (l / 2) ≤ 2 * l)
    exact pot_step h0 h1 h2 (Nat.cast_nonneg _)
      (by exact_mod_cast (by unfold bd; omega : bd (l / 2) i ≤ bd l i)) hbl hb1 hT0
      (child_sq hl0 h0 h1 rfl hdev) hte hc hC hcC
  · have h0 : (0 : ℝ) < (l - l / 2 : ℕ) := by exact_mod_cast (by omega : 0 < l - l / 2)
    have h1 : (l : ℝ) ≤ 3 * (l - l / 2 : ℕ) := by exact_mod_cast (by omega : l ≤ 3 * (l - l / 2))
    have h2 : (3 : ℝ) * (l - l / 2 : ℕ) ≤ 2 * l := by exact_mod_cast (by omega : 3 * (l - l / 2) ≤ 2 * l)
    refine pot_step h0 h1 h2 (Nat.cast_nonneg _)
      (by exact_mod_cast (by unfold bd; omega : bd (l - l / 2) (i - l / 2) ≤ bd l i)) hbl hb1 hT0
      (child_sq (u := -((qsplit l k x : ℝ) - (l / 2 : ℕ) * (k / l))) hl0 h0 h1 ?_ (by rwa [neg_sq])) hte hc hC hcC
    rw [Nat.cast_sub a2, Nat.cast_sub (by omega : l / 2 ≤ l)]; field_simp; ring

end LastTools
