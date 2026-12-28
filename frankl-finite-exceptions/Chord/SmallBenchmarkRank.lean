module

public import Chord.FiniteBenchmarkStrict

@[expose] public section

open Set

namespace Chord

private theorem binCDF_small_gt_star {d k : ℕ} {x : ℝ}
    (hd : d = 2 ∨ d = 3) (hk : 0 < k) (hfeas : (k : ℝ)+x ≤ d) (hx : 0 < x) :
    binCDF d k (((k : ℝ)+x)/d) < (1-x/d)^d := by
  have hkd : k < d := by exact_mod_cast (show (k : ℝ) < d by linarith)
  rcases hd with rfl | rfl
  · have he : k = 1 := by omega
    subst k
    have hp : 0 < 2*(x-1/2)^2+1/2 := by positivity
    norm_num [binCDF,Finset.sum_range_succ] at *
    nlinarith only [hp]
  · have he : k = 1 ∨ k = 2 := by omega
    rcases he with rfl | rfl
    · have hx₂ : 0 ≤ 2-x := by push_cast at hfeas; linarith
      have hp : 0 < 1+3*(x-1)^2*(2-x) :=
        add_pos_of_pos_of_nonneg zero_lt_one (by positivity)
      norm_num [binCDF,Finset.sum_range_succ] at *
      nlinarith only [hp]
    · have hp : 0 < 15*(x-1/2)^2+17/4 := by positivity
      norm_num [binCDF,Finset.sum_range_succ] at *
      nlinarith only [hp]

theorem small_candidate_lt_star {d k : ℕ} {c l : ℝ} (hd : d = 2 ∨ d = 3)
    (hc : 1 ≤ c) (hl : 0 < l) (hk : 0 < k) (hfeas : c*((k : ℝ)+l) ≤ d) :
    candidate d c l k < candidate d c l 0 := by
  have hc₀ := zero_lt_one.trans_le hc
  have hx : 0 < c*l := mul_pos hc₀ hl
  have hd₀ : (0 : ℝ) < d := by rcases hd with rfl | rfl <;> norm_num
  have hparam : (k : ℝ)+c*l ≤ c*((k : ℝ)+l) := by
    have h := mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α := ℝ) k)
    rw [one_mul] at h
    nlinarith only [h]
  have hfeas' := hparam.trans hfeas
  have hkd : k < d := by exact_mod_cast (show (k : ℝ) < d by linarith)
  have h₁ : ((k : ℝ)+c*l)/(d : ℝ) ∈ Icc 0 1 :=
    ⟨by positivity,(div_le_one hd₀).mpr hfeas'⟩
  have h₂ : c*((k : ℝ)+l)/(d : ℝ) ∈ Icc 0 1 :=
    ⟨by positivity,(div_le_one hd₀).mpr hfeas⟩
  have h := (binCDF_strictAntiOn hkd).antitoneOn h₁ h₂ (div_le_div_of_nonneg_right hparam hd₀.le)
  rw [candidate_zero_formula]
  exact h.trans_lt (binCDF_small_gt_star hd hk hfeas' hx)

theorem V_eq_star_of_two_or_three {d : ℕ} {c l : ℝ} (hd : d = 2 ∨ d = 3)
    (hc : 1 ≤ c) (hl : 0 < l) (hfeas : c*l ≤ d) :
    V d c l = (1-c*l/d)^d := by
  have hpos : (0 : ℝ) < d := by rcases hd with rfl | rfl <;> norm_num
  rw [← candidate_zero_formula]
  apply le_antisymm
  · apply csSup_le (by exact ⟨0,mem_insert _ _⟩)
    rintro x (rfl | ⟨k,hk,rfl⟩)
    · rw [candidate_zero_formula]
      exact pow_nonneg (sub_nonneg.mpr ((div_le_one hpos).mpr hfeas)) _
    · rcases Nat.eq_zero_or_pos k with rfl | hk₀
      · exact le_rfl
      · exact (small_candidate_lt_star hd hc hl hk₀ hk).le
  · exact le_csSup (feasible_bounded hc hl) (mem_insert_of_mem _ ⟨0,by simpa using hfeas,rfl⟩)

end Chord
