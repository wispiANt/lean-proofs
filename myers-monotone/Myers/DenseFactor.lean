module

public import Myers.DenseBase

@[expose] public section

namespace Myers.K7.Central

def factor (q z : ℚ) := 1+24/25*z+2/5*z*(z-q)

theorem factor_start {q z : ℚ} (hz : 0 ≤ z) (hs : z = 0 ∨ q ≤ z) : 1 ≤ factor q z := by
  unfold factor
  rcases hs with rfl|h
  · norm_num
  nlinarith

theorem factor_next {q z : ℚ} (hq : 0 ≤ q) (hz : 0 ≤ z) (hs : z = 0 ∨ q ≤ z) :
    factor q (z+q) ≤ (1+24/25*q)*factor q z := by
  have h₁ : 0 ≤ z*(z-q) := by
    rcases hs with rfl|h
    · simp
    exact mul_nonneg hz (sub_nonneg.mpr h)
  unfold factor
  linarith only [mul_nonneg hq h₁,mul_nonneg hq hz]

theorem factor_bound {q z v c a : ℚ} (hq : q ≤ 1) (hz : 0 ≤ z)
    (hs : z = 0 ∨ q ≤ z) (hc : v ≤ c) (hc' : c ≤ 2*v)
    (ha : 19/6*v+c/2 ≤ a) : 2*c + 4*z*v ≤ factor q z * a := by
  have he : 0 ≤ factor q z := by linarith [factor_start hz hs]
  have h₁ : 2 + 4*z ≤ factor q z * (11/3) := by
    unfold factor
    nlinarith [sq_nonneg (z-2/3)]
  have h₂ : 4 + 4*z ≤ factor q z * (25/6) := by
    have hpos : 0 ≤ z*(z-q) := by
      rcases hs with rfl|h
      · simp
      exact mul_nonneg hz (sub_nonneg.mpr h)
    unfold factor
    linarith
  linarith only [mul_le_mul_of_nonneg_left ha he,
    mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr hc'),
    mul_le_mul_of_nonneg_right h₂ (sub_nonneg.mpr hc)]

theorem ratio_aux {s t q : ℚ} (hs : 29 ≤ s) (ht : 2 ≤ t) (hq : q*(s+t) ≤ s) :
    (1+24/25*q)*t^2 ≤ (t-1)*(t+s) := by
  apply le_of_mul_le_mul_left _ (by linarith : 0 < s+t)
  have h₁ : 0 ≤ (s-25)*t^2 := mul_nonneg (by linarith) (sq_nonneg _)
  have h₂ : 0 ≤ s*((t-1)*(s-2)-2) := mul_nonneg (by linarith) (by nlinarith)
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right hq (sq_nonneg t)]

def q (s m : ℕ) : ℚ := s / ((s:ℚ)+m+1)
def z (s m i : ℕ) := ((m:ℚ)-i)*q s m
theorem q_nonneg (s m) : 0 ≤ q s m := by unfold q;positivity
theorem q_le (s m) : q s m ≤ 1 := by
  unfold q
  rw [div_le_one (by positivity)]
  linarith [Nat.cast_nonneg (α:=ℚ) m]

theorem z_spec {i m : ℕ} (hi : i ≤ m) (s : ℕ) :
    0 ≤ z s m i ∧ (z s m i = 0 ∨ q s m ≤ z s m i) := by
  have hn := q_nonneg s m
  unfold z
  rcases hi.eq_or_lt with rfl|h
  · simp
  have he : (i:ℚ)+1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt h
  constructor
  · exact mul_nonneg (by linarith) hn
  · right; nlinarith

open Rect
variable {s h m : ℕ} (H : Central s h m) (o : Bool)
include H

theorem factor_step {i : ℕ} (hi : 1 ≤ i) (him : i+1 ≤ m) :
    (i+s+1:ℚ) * factor (q s m) (z s m i) * (B s i)^2 ≤
      (i:ℚ) * factor (q s m) (z s m (i+1)) * (B s (i+1))^2 := by
  have ht : (2:ℚ) ≤ i+1 := by exact_mod_cast Nat.succ_le_succ hi
  have hq : q s m*((s:ℚ)+(i+1)) ≤ s := by
    unfold q
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith [show (i:ℚ)+1 ≤ m by exact_mod_cast him]
  have hr := ratio_aux (by exact_mod_cast H.s29 : (29:ℚ) ≤ s) ht hq
  obtain ⟨hz,hz'⟩ := z_spec him s
  have hf := factor_next (q_nonneg s m) hz hz'
  rw [show z s m (i+1)+q s m=z s m i by unfold z;push_cast;ring] at hf
  have hf' := factor_start hz hz'
  rw [B_succ,div_pow,← mul_div_assoc,le_div_iff₀ (by positivity)]
  have hk : 0 ≤ ((i:ℚ)+s+1)*(B s i)^2 := by positivity
  linarith only [mul_le_mul_of_nonneg_right hr (mul_nonneg hk (le_trans (by norm_num) hf')),
    mul_le_mul_of_nonneg_right hf (mul_nonneg hk (sq_nonneg ((i:ℚ)+1)))]

theorem intercept_dense {i : ℕ} (hi : 1 ≤ i) (him : i ≤ m) :
    factor (q s m) (z s m i) * I o s h m * (B s i)^2 ≤ I o s h i * (W s m)^2 := by
  induction him using Nat.decreasingInduction with
  | self => simp [z,factor,W]
  | of_succ i him ih =>
    have h₁ := H.factor_step hi him
    have h₂ := intercept_step o s h (show i ≤ h by have := H.lo; omega) H.pos
    have h₃ := ih (by omega)
    have hp : 0 < (i+s+1:ℚ) := by positivity
    apply le_of_mul_le_mul_left _ hp
    linarith only [mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (α:=ℚ) (I o s h m)),
      mul_le_mul_of_nonneg_right h₂ (sq_nonneg (W s m)),
      mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg (α:=ℚ) i)]
end Myers.K7.Central
