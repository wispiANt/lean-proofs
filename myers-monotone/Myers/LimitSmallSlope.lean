module

public import Myers.LimitSmallCenter
public import Myers.LimitRadius
public import Myers.LimitRectNum

@[expose] public section

namespace Myers.K7.Limit.Small
open Finset

variable {s h i : ℕ} {o : Bool}

theorem root_bound (hs : 2 ≤ s) {r x : ℚ} (hr : r^s ≤ x) (hi : X o s h * x ≤ B s i) :
    r*N o s h ≤ 2*i+s+1 := by
  have hn := N_pos o s h
  have hf : 0 < (s.factorial:ℚ) := by positivity
  rw [mul_comm (X o s h),X,← mul_div_assoc,div_le_iff₀ hf,mul_comm _ (s.factorial:ℚ)] at hi
  have he : (r*(N o s h/2))^s ≤ ((2*i+s+1:ℚ)/2)^s := by
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_right hr (by positivity)).trans (hi.trans (rank_upper s i))
  by_contra! hl
  exact he.not_gt (pow_lt_pow_left₀ (by linarith) (by positivity) (by omega))

theorem slope_upper (hs : 2 ≤ s) (hh : cutoff o s - s ≤ h)
    {r x : ℚ} (hr : r^s ≤ x) :
    slope o s h (X o s h * x) ≤
      Y o s h * Rect.plus o s (N o s (cutoff o s-s)) r := by
  let n := N o s (cutoff o s-s)
  have hn := N_pos o s h
  have hn' : 0 < n := N_pos _ _ _
  have hy := Y_pos o s h
  obtain ⟨i,hi⟩ := step_exists s h (X o s h*x)
  rw [slope_step o s h hi,Myers.Rect.Q]
  split
  next hle =>
    have e := root_bound hs hr (i:=i) (h:=h) (o:=o) (hi.2.2 _ le_rfl hle).le
    have hm : (2*((h-i:ℕ):ℚ)+↑(s+o.toNat)+1)/2 ≤
        (N o s h /2) * (2-r+1/n) := by
      have ep : 1 ≤ N o s h*(1/n) := by
        rw [← mul_div_assoc,mul_one,one_le_div hn']
        exact N_min hh
      have he : 2*N o s h=2*((h:ℚ)+s)+1+o.toNat := by unfold N; ring
      rw [Nat.cast_sub hle]
      push_cast
      linarith
    let t := s+o.toNat
    have hp := rank_upper t (h-i)
    have hf : 0 < (t.factorial:ℚ) := by positivity
    change B t (h-i) ≤ (N o s h/2)^t / (t.factorial:ℚ) * (max 0 (2-r+1/n))^t
    rw [div_mul_eq_mul_div,le_div_iff₀ hf,mul_comm (B _ _),← mul_pow]
    exact hp.trans (pow_le_pow_left₀ (by positivity)
      (hm.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))) _)
  next =>
    rw [Nat.cast_zero,Rect.plus]
    positivity

theorem z_upper (o : Bool) (s h : ℕ) {a b : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    X o s h * Z o s h a b ≤ bar o s * Y o s h * a * b := by
  have hx := X_pos o s h
  cases o
  · have he : Ze s h a b ≤ a*b := by
      rw [Ze]
      calc
        _ ≤ ∑ i ∈ range (h+1), dl s a i * b :=
          sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (min_le_left _ _) (dl_nonneg ha i)
        _ ≤ _ := by
          rw [← sum_mul,dl_sum]
          exact mul_le_mul_of_nonneg_right (min_le_left _ _) hb
    change X false s h * Ze s h a b ≤ 1 * X false s h * a * b
    linarith [mul_le_mul_of_nonneg_left he hx.le]
  have hn := N_pos true s h
  have he : Zo s h a b ≤ ((h:ℚ)+1)*(a*b) := by
    rw [Zo]
    calc
      _ ≤ ∑ _i ∈ range (h+1), a*b := sum_le_sum fun i _ =>
        mul_le_mul (min_le_left _ _) (min_le_left _ _) (le_min hb (by positivity)) ha
      _ = _ := by simp
  have h1 : (h:ℚ)+1 ≤ N true s h := by simp [N]
  have h2 : bar true s * Y true s h = X true s h * N true s h := by
    simp [bar,Y,X,pow_succ,Nat.factorial_succ]
    field_simp
  rw [h2]
  change X true s h * Zo s h a b ≤ _
  linarith [mul_le_mul_of_nonneg_left (he.trans (mul_le_mul_of_nonneg_right h1
    (mul_nonneg ha hb))) hx.le]

end Myers.K7.Limit.Small
