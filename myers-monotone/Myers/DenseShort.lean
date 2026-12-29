module

public import Myers.DensePrefix

@[expose] public section

namespace Myers.K7
open Finset Rect Central

theorem Z_even_bound (s h : ℕ) {a b : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Z false s h a b ≤ a*b := by
  change Ze s h a b ≤ _
  unfold Ze
  calc
    _ ≤ ∑ j ∈ range (h+1), dl s a j * b := by
      refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (min_le_left _ _) (dl_nonneg ha _)
    _ ≤ _ := by rw [← sum_mul,dl_sum]; exact mul_le_mul_of_nonneg_right (min_le_left _ _) hb

theorem Z_odd_bound (s h m : ℕ) (hl : 2*m ≤ h) (hh : h ≤ 2*m+1)
    {a b : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Z true s h a b ≤ b*B (s+1) m + a*prefixR s m b := by
  have he (g : ℕ → ℚ) :
      ∑ i ∈ range (h+1), (if i ≤ m then g i else 0) = ∑ i ∈ range (m+1), g i := by
    rw [← sum_filter]
    congr 1
    ext i
    simp
    omega
  have hr : B (s+1) m = ∑ i ∈ range (m+1), B s i := by
    simp only [B,R,w_succ (s+1),P,Nat.cast_sum]
  rw [hr,prefixR,← he,← he (fun i => min b (B s i)),mul_sum,mul_sum]
  rw [← sum_range_reflect (f:=fun i => a*(if i ≤ m then min b (B s i) else 0)),← sum_add_distrib]
  change Zo s h a b ≤ _
  apply sum_le_sum
  intro i hi
  have hi := mem_range.mp hi
  rw [show h+1-1-i=h-i by omega]
  have hc : 0 ≤ min b (B s (h-i)) := le_min hb (Bpos _ _).le
  by_cases hm : i ≤ m
  · rw [ite_eq_left hm]
    apply le_add_of_le_of_nonneg
    · rw [mul_comm b]
      exact mul_le_mul (min_le_right _ _) (min_le_left _ _) hc (Bpos _ _).le
    · split <;> first | exact mul_nonneg ha hc | simp
  rw [ite_eq_right hm,ite_eq_left (show h-i ≤ m by omega),mul_zero,zero_add]
  exact mul_le_mul_of_nonneg_right (min_le_left _ _) hc

theorem prefix_fifth (s m : ℕ) :
    prefixR s m (W s m/5) ≤ 9/10 * B (s+1) m := by
  have hw : 0 < B s m := Bpos _ _
  have hp := prefix_square s m (show 0 ≤ B s m/5 by positivity)
  rw [B_succ_s,← mul_div_assoc,le_div_iff₀ (by positivity),mul_comm _ ((s:ℚ)+1)]
  apply le_of_sq_le_sq _ (by positivity)
  unfold W
  linarith only [hp,sq_nonneg (((m:ℚ)+s+1)*B s m)]

namespace Central
variable {s h m : ℕ} (H : Central s h m) (o : Bool)
include H
theorem fifth_Z {a : ℚ} (ha : 0 ≤ a) (ha' : a ≤ 6/5 * W s m) :
    Z o s h a (W s m/5) ≤ 32/25 * V o s m := by
  have hw : 0 < W s m := Bpos _ _
  cases o
  · change _ ≤ 32/25 * (W s m * W s m)
    exact (Z_even_bound s h ha (by positivity)).trans (by nlinarith)
  · apply (Z_odd_bound s h m H.lo H.hi ha (by positivity)).trans
    change _ ≤ 32/25 * (W s m * B (s+1) m)
    linarith only [mul_le_mul_of_nonneg_left (prefix_fifth s m) ha,
      mul_le_mul_of_nonneg_right ha' (Bpos (s+1) m).le]

theorem short_test {a b : ℚ} {i : ℕ} (hi : 1 ≤ i) (hi' : i ≤ h)
    (hr : W s m/5 ≤ R s i) (hr' : 2*a ≤ R s (h-i+1))
    (ha : W s m/2 ≤ a) (ha' : a ≤ 6/5 * W s m)
    (hb : 0 ≤ b) (hb' : b ≤ W s m/5) : Good o s h a b := by
  have hw : 0 < W s m := Bpos _ _
  have hd : 0 < D o s h := Bpos _ _
  apply small_test o s h hi hi' hr' hb (by linarith) hb' hr (by positivity)
  have h₁ := H.growth o (by positivity : 0 < W s m/5) hw.le 82 (by norm_num; linarith)
  have h₂ := H.fifth_Z o (by linarith) ha'
  have h₃ : 0 ≤ slope o s h a := by
    obtain ⟨j,hj⟩ := step_exists s h a
    rw [slope_step o s h hj]; positivity
  have h₄ := mul_le_mul_of_nonneg_right ha h₃
  linarith only [H.center o,H.mass o,(H.bounds o).1,H.peak o a,h₁,h₂,h₄,hd]
end Central
end Myers.K7
