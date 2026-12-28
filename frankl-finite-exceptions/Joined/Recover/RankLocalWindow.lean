module

public import Joined.Recover.RankLocalError

@[expose] public section

namespace Window.Recover

private theorem integer_step_oscillation (F : ℤ → ℝ) (S : ℕ) (E : ℝ)
    (hE : 0 ≤ E)
    (hstep : ∀ i : ℤ, -(S : ℤ) ≤ i → i < S → |F (i+1)-F i| ≤ E)
    {j : ℤ} (hj : |j| ≤ S) : |F j-F 0| ≤ (S : ℝ)*E := by
  have h₁ (k : ℕ) (hk : k ≤ S) : |F k-F 0| ≤ (k : ℝ)*E := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hh := abs_sub_le (F ((k : ℤ)+1)) (F k) (F 0)
      have h := hstep k (by omega) (by omega)
      push_cast
      nlinarith only [hh,h,ih (by omega)]
  have h₂ (k : ℕ) (hk : k ≤ S) : |F (-(k : ℤ))-F 0| ≤ (k : ℝ)*E := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hh := abs_sub_le (F (-((k : ℤ)+1))) (F (-(k : ℤ))) (F 0)
      have h := hstep (-((k : ℤ)+1)) (by omega) (by omega)
      rw [show -((k : ℤ)+1)+1=-(k : ℤ) by omega,abs_sub_comm] at h
      push_cast
      nlinarith only [hh,h,ih (by omega)]
  rcases j with j | j
  · have hj' : j ≤ S := by simpa using hj
    exact (h₁ j hj').trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj') hE)
  · have hj' : j+1 ≤ S := by
      have hh : -((j+1 : ℕ) : ℤ) = Int.negSucc j := rfl
      rw [← hh,abs_neg,abs_of_nonneg (Int.natCast_nonneg _)] at hj
      exact_mod_cast hj
    exact (h₂ (j+1) hj').trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj') hE)

set_option maxHeartbeats 900000 in
/-- A uniform local rank-count comparison with the exponential tangent.
The error is quadratic in the radius of the local window. -/
theorem rank_local_log_count {a : Parameters} (b : Split a) (hm : b.m ≤ a.n) (hK : b.K ≤ a.d)
    {S : ℕ} {M : ℝ} (hM : 0 < M)
    (hK₀ : M ≤ b.K) (hm₀ : M ≤ (b.m : ℝ)-b.K)
    (hg₀ : M ≤ b.g) (hN₀ : M ≤ (b.N : ℝ)-b.g)
    (hs : (S : ℝ)+1 ≤ M/2) {j : ℤ} (hj : |j| ≤ S) :
    |Real.log (b.W j/b.W 0)-centeredRankSlope b*j| ≤
      8*((S : ℝ)+1)^2/M := by
  have hnonempty (l : ℤ) (hlo : -(S : ℤ) ≤ l) (hhi : l ≤ S) : (b.rank l).Nonempty := by
    have hloR : -(S : ℝ) ≤ (l : ℝ) := by exact_mod_cast hlo
    have hhiR : (l : ℝ) ≤ S := by exact_mod_cast hhi
    apply rank_nonempty_of_bounds hm hK
    · exact_mod_cast (show (0 : ℝ) ≤ (b.K : ℝ)+l by linarith only [hK₀,hloR,hs,hM])
    · exact_mod_cast (show (b.K : ℝ)+l ≤ b.m by linarith only [hm₀,hhiR,hs,hM])
    · exact_mod_cast (show (0 : ℝ) ≤ (b.g : ℝ)-l by linarith only [hg₀,hhiR,hs,hM])
    · exact_mod_cast (show (b.g : ℝ)-l ≤ b.N by linarith only [hN₀,hloR,hs,hM])
  have hpos (l : ℤ) (hlo : -(S : ℤ) ≤ l) (hhi : l ≤ S) : 0 < b.W l := by
    have hne := hnonempty l hlo hhi
    have hsne : (slice a.n a.d).Nonempty := ⟨hne.choose,(Finset.mem_filter.mp hne.choose_spec).1⟩
    unfold Split.W
    exact div_pos (by exact_mod_cast Finset.card_pos.mpr hne) (by exact_mod_cast Finset.card_pos.mpr hsne)
  let F (l : ℤ) := Real.log (b.W l) - centeredRankSlope b*l
  let E := 8*((S : ℝ)+1)/M
  have hstep (i : ℤ) (hi : -(S : ℤ) ≤ i) (hi' : i < S) : |F (i+1)-F i| ≤ E := by
    have h := rank_ratio b i hm hK (hnonempty i hi (by omega))
    have hS : |(i : ℝ)| ≤ S := abs_le.mpr
      ⟨by exact_mod_cast hi,by exact_mod_cast (show i ≤ S by omega)⟩
    have hErr := rank_log_ratio_error b hM hK₀ hm₀ hg₀ hN₀ (show |(i : ℝ)|+1 ≤ M/2 by linarith only [hS,hs])
    rw [← h,Real.log_div (hpos (i+1) (by omega) (by omega)).ne'
      (hpos i hi (by omega)).ne'] at hErr
    have he : F (i+1)-F i = Real.log (b.W (i+1))-Real.log (b.W i)-centeredRankSlope b := by
      unfold F
      push_cast
      ring
    rw [he]
    exact hErr.trans (by dsimp [E]; gcongr)
  have hh := integer_step_oscillation F S E (by dsimp [E]; positivity) hstep hj
  have hj' := abs_le.mp hj
  rw [Real.log_div (hpos j hj'.1 hj'.2).ne' (hpos 0 (by omega) (by omega)).ne']
  have he : Real.log (b.W j)-Real.log (b.W 0)-centeredRankSlope b*j = F j-F 0 := by
    dsimp [F]
    push_cast
    ring
  rw [he]
  refine hh.trans ?_
  dsimp [E]
  rw [← mul_div_assoc,div_le_div_iff_of_pos_right hM]
  nlinarith only [Nat.cast_nonneg (α := ℝ) S]

end Window.Recover
