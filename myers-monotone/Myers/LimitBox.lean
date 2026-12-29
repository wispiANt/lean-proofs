module

public import Myers.LimitTransfer
public import Myers.LimitRadius
public import Myers.ContinuumBeta
public import Myers.LargeTail

@[expose] public section

/-! Rectangle domain for L5. -/
namespace Myers.K7.Limit
open Myers.Rect
variable {o : Bool} {s h : ℕ}

theorem box_radius (hs : 2 ≤ s) {x : ℚ} (hx : 0 ≤ x) {i : ℕ} (hi : x ≤ B s i) :
    rt s (normX o s h x) * (N o s h : ℝ) ≤ 2*i+s+1 := by
  have hf : 0 < (s.factorial : ℚ) := by positivity
  have hn : 0 < N o s h := by unfold N;positivity
  have hx' : 0 < X o s h := by unfold X; positivity
  have hr : x/(X o s h) ≤ (((2:ℚ)*i+s+1)/N o s h)^s := by
    rw [X,div_div_eq_mul_div,div_le_iff₀ (by positivity),← mul_pow,
      show ((2:ℚ)*i+s+1)/N o s h*(N o s h/2) = (2*i+s+1:ℚ)/2 by field_simp]
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left hi hf.le).trans (rank_upper s i)
  have hr' : normX o s h x ≤ (((2:ℝ)*i+s+1)/N o s h)^s := by
    unfold normX
    exact_mod_cast hr
  have hn' : (0:ℝ) < N o s h := by exact_mod_cast hn
  rw [← le_div_iff₀ hn']
  have hp := rt_mono s (show 0 ≤ normX o s h x by unfold normX;positivity) hr'
  rwa [pow_rt (by omega) (by positivity)] at hp

theorem box_sum (hs : 2 ≤ s) (hh : cutoff o s - s ≤ h) {x y : ℚ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : y < T s h x) :
    rt s (normX o s h x) + rt s (normX o s h y) ≤ 2+(1-o.toNat : ℝ)/nMin o s := by
  obtain ⟨i,hi⟩ := step_exists s h x
  rw [(formula o s h).T_step _ _ hx hi] at ht
  split at ht
  next hi' =>
    have h₁ := box_radius (o:=o) (h:=h) hs hx (hi.2.2 i le_rfl hi').le
    have h₂ := box_radius (o:=o) (h:=h) hs hy ht.le
    have hn := nMin_pos o s
    have hn' := nMin_le o s h hh
    have hn₁ : 0 ≤ 1-(o.toNat:ℝ) := by cases o <;> norm_num
    refine le_trans ?_ (add_le_add_right (div_le_div_of_nonneg_left hn₁ hn hn') _)
    rw [← sub_le_iff_le_add',le_div_iff₀ (hn.trans_le hn')]
    rw [Nat.cast_sub hi'] at h₂
    unfold N at *
    push_cast at *
    linarith
  · exact (ht.not_ge hy).elim

theorem box_height (hs : 2 ≤ s) (hh : cutoff o s - s ≤ h) {b : ℚ}
    (hb : b < 3*X o s h + T s h (3*X o s h)) :
    normX o s h b ≤ 3 + (2+(1-o.toNat : ℝ)/nMin o s - rt s 3)^s := by
  have hx : 0 < X o s h := by unfold X N;positivity
  have hx' : (0:ℝ) < X o s h := by exact_mod_cast hx
  have eq : normX o s h (3*X o s h) = 3 := by
    unfold normX;push_cast;field_simp
  have hnn : rt s 3 ≤ 2+(1-o.toNat : ℝ)/nMin o s := by
    have he : (3:ℝ) ≤ 2^s := by
      have ht := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hs
      linarith
    have ht := rt_mono s (by norm_num) he
    rw [pow_rt (by omega) (by norm_num)] at ht
    exact ht.trans (le_add_of_nonneg_right (div_nonneg
      (by cases o <;> norm_num) (nMin_pos o s).le))
  rcases le_total b (3*X o s h) with hl|hl
  · have he : normX o s h b ≤ normX o s h (3*X o s h) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hl) hx'.le
    rw [eq] at he
    exact he.trans (le_add_of_nonneg_right (pow_nonneg (sub_nonneg.mpr hnn) _))
  have hu := box_sum (o:=o) hs hh (by positivity : 0 ≤ 3*X o s h)
    (sub_nonneg.mpr hl) (by linarith)
  rw [eq] at hu
  have hy : 0 ≤ normX o s h (b-3*X o s h) := by
    unfold normX
    exact div_nonneg (by exact_mod_cast sub_nonneg.mpr hl) hx'.le
  have ht := pow_le_pow_left₀ (rt_nonneg s hy) (le_sub_iff_add_le'.mpr hu) s
  rw [rt_pow (by omega) hy] at ht
  have he : normX o s h (b-3*X o s h) = normX o s h b - normX o s h (3*X o s h) := by
    unfold normX;rw [Rat.cast_sub,sub_div]
  rw [he,eq] at ht
  linarith
end Myers.K7.Limit
