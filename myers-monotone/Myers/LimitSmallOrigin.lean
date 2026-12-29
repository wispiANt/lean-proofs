module

public import Myers.LimitSmallChecks
public import Myers.LimitSmallSlope
public import Myers.ScalarIntercept

@[expose] public section

namespace Myers.K7.Limit.Small
open Myers.Rect

variable {o : Bool} {s h : ℕ}

def Low (o : Bool) (s h j : ℕ) (x : ℚ) :=
  X o s h * Y o s h * lower o s j ≤ U o s h (X o s h * x)

theorem corner_rank (hs : 2 ≤ s) (hh : cutoff o s - s ≤ h)
    (hv : valid o s) {i : ℕ} (hi : Step s h (X o s h * alpha o s) i) (hih : i ≤ h) :
    B s i ≤ X o s h * upper o s := by
  obtain ⟨ha,_,ha',_,_,_,_,_,_,hp,_⟩ := hv
  have hp' : p o s ≤ 2*(i:ℚ) := by
    have he := root_bound hs ha' (i:=i) (h:=h) (hi.2.2 _ le_rfl hih).le
    rw [p,n]
    linarith [mul_le_mul_of_nonneg_right (N_min hh) ha]
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by
    intro e; rw [e,Nat.cast_zero] at hp'; linarith)
  rw [B_succ]
  rw [Nat.cast_succ] at hp'
  have e : B s i ≤ X o s h * alpha o s := hi.2.1 _ (by omega)
  have hx := X_pos o s h
  have ht := alpha_pos o s
  calc
    _ = B s i * (1 + (s:ℚ)/(i+1)) := by field_simp; ring
    _ ≤ X o s h * alpha o s * (1+2*s/p o s) := by
      apply mul_le_mul e _ (by positivity) (by positivity)
      apply add_le_add_right
      rw [div_le_div_iff₀ (by positivity) hp]
      linarith [mul_le_mul_of_nonneg_left hp' (Nat.cast_nonneg (α:=ℚ) s)]
    _ = _ := by rw [upper,mul_assoc]

theorem intercept (hs : 2 ≤ s) (hh : cutoff o s - s ≤ h)
    (hv : valid o s) (hl : Low o s h 0 (alpha o s))
    {i : ℕ} (hi : Step s h (X o s h * alpha o s) i) (hih : i ≤ h) :
    2*bar o s*Y o s h*(B s i)^2 ≤ X o s h * I o s h i := by
  have hR := corner_rank hs hh hv hi hih
  obtain ⟨_,_,ha,_,_,_,_,_,_,_,_,hc,_⟩ := hv
  have hx := X_pos o s h
  have hy := Y_pos o s h
  have hb := bar_pos o s
  have hg : slope o s h (X o s h * alpha o s) ≤ Y o s h * grad o s 0 :=
    slope_upper hs hh ha
  rw [slope_step o s h hi] at hg
  unfold Low at hl
  rw [U_step o s h hi] at hl
  have hl' : X o s h * Y o s h * (2*bar o s*upper o s^2) ≤ I o s h i := by
    linarith only [hl,mul_le_mul_of_nonneg_left hc (mul_pos hx hy).le,
      mul_le_mul_of_nonneg_left hg (mul_pos hx (alpha_pos o s)).le]
  linarith only [mul_le_mul_of_nonneg_left hl' hx.le,
    mul_le_mul_of_nonneg_left (mul_self_le_mul_self (Bpos s i).le hR)
      (show 0 ≤ 2*bar o s*Y o s h by positivity)]

theorem origin (hs : 2 ≤ s) (hs' : s ≤ 28) (hh : cutoff o s - s ≤ h)
    (hv : valid o s) (hl : Low o s h 0 (alpha o s)) {a b : ℚ}
    (hb : 1 ≤ b) (ha : b ≤ a) (he : a ≤ X o s h * alpha o s) : Good o s h a b := by
  have hx := X_pos o s h
  have hy := Y_pos o s h
  have hc := center hs hs' hh
  obtain ⟨i,hi⟩ := step_exists s h (X o s h * alpha o s)
  obtain ⟨j,hj⟩ := step_exists s h a
  have h1 : 1 ≤ j := by
    by_contra! hn
    have e := hj.2.2 0 (by omega) (by omega)
    simp [R,w_choose] at e
    linarith
  have h2 : j ≤ i := by
    by_contra! hn
    have h3 := hj.1
    exact (hi.2.2 i le_rfl (by omega)).not_ge ((hj.2.1 i hn).trans he)
  have hu : alpha o s ≤ upper o s ∧ upper o s ≤ 1/8 := by
    obtain ⟨_,_,_,_,_,_,_,_,_,hp,hu,_⟩ := hv
    refine ⟨?_,hu⟩
    have h0 : 0 ≤ 2*s/p o s := by positivity
    rw [upper,mul_add,mul_one]
    exact le_add_of_nonneg_right (mul_nonneg (alpha_pos _ _).le h0)
  have h3 : i ≤ h/2 := by
    by_contra! hn
    linarith [hi.2.1 _ hn,mul_le_mul_of_nonneg_left (hu.1.trans hu.2) hx.le]
  have h4 : 2*a ≤ (R s (h-j+1) : ℚ) := by
    have e : (R s (h/2) : ℚ) ≤ R s (h-j+1) := by
      exact_mod_cast R_mono s (show h/2 ≤ h-j+1 by omega)
    linarith [mul_le_mul_of_nonneg_left (hu.1.trans hu.2) hx.le]
  have h5 : a ≤ B s j := (hj.2.2 j le_rfl (by omega)).le
  refine small_test o s h h1 (by omega) h4 (by linarith) ha ha h5 (by linarith) ?_
  rw [U_step o s h hj,slope_step o s h hj]
  suffices 2*Z o s h a a ≤ I o s h j by linarith
  have e := intercept hs hh hv hl hi (by omega)
  have e' := intercept_ratio o s h hs h1 h2 (by omega)
  have hbar := bar_pos o s
  have h6 : 2*bar o s*Y o s h*(B s j)^2 ≤ X o s h * I o s h j := by
    apply le_of_mul_le_mul_right _ (pow_pos (Bpos s i) 2)
    linarith only [mul_le_mul_of_nonneg_right e (sq_nonneg (B s j)),
      mul_le_mul_of_nonneg_left e' hx.le]
  have ha0 : 0 ≤ a := by linarith
  apply le_of_mul_le_mul_left _ hx
  linarith only [z_upper o s h ha0 ha0,h6,
    mul_le_mul_of_nonneg_left (mul_self_le_mul_self ha0 h5)
      (show 0 ≤ bar o s*Y o s h by positivity)]

end Myers.K7.Limit.Small
