module

public import Mathlib.Tactic
public import EK.FiniteData

@[expose] public section


namespace EK.Finite

theorem small_choose (k : Nat) (hk : 4 ≤ k) (hz : k ≤ 8) :
    cap k 3 < ((3*k+3).choose (k+1) : Rat)/(3*((4*k+1).choose (k+1) : Rat)) := by
  rw [Nat.choose_eq_factorial_div_factorial (show k+1 ≤ 3*k+3 by omega),
      Nat.choose_eq_factorial_div_factorial (show k+1 ≤ 4*k+1 by omega)]
  interval_cases k <;> decide +kernel

theorem checks (k : Nat) (hk : 4 ≤ k) (hz : k ≤ 63) : Checks k := by
  simpa [Nat.sub_add_cancel hk] using all_checks ⟨k-4, by omega⟩

theorem slope_lower (k : Nat) (hk : 4 ≤ k) (hz : k ≤ 63)
    (y : Rat) (hy : 0 ≤ y) :
    delta k y ≤ (1-y)*s₀ k + y*s₁ k := by
  obtain ⟨_,_,_,_,_,_,_,_,_,h₀,h₁,h₂⟩ := checks k hk hz
  have h : 0 ≤ s₁ k-s₀ k := sub_nonneg.mpr h₁
  rw [show (1-y)*s₀ k + y*s₁ k = s₀ k+(s₁ k-s₀ k)*y by ring]
  by_cases hky : k = 4 ∧ ¬ y < 4/5
  · rw [show delta k y = delta k (4/5) by simp [delta, hky.1, hky.2]]
    exact h₂.trans (add_le_add_right (mul_le_mul_of_nonneg_left (le_of_not_gt hky.2) h) _)
  · rw [show delta k y = delta k 0 by
          by_cases h4 : k = 4
          · simp [delta, h4, show y < 4/5 by tauto, show (0 : Rat) < 4/5 by norm_num]
          · simp [delta, h4]]
    exact h₀.trans (le_add_of_nonneg_right (mul_nonneg h hy))

theorem verified_rows (k : Nat) (hk : 4 ≤ k) (hz : k ≤ 63)
    (y : Rat) : verified k y = true := by
  have h : verified k 0 = true := by
    simpa [Nat.sub_add_cancel hk] using all_rows ⟨k-4, by omega⟩
  by_cases h4 : k = 4
  · subst k
    by_cases hy : y < 4/5
    · simpa [verified, rows, g, hy, show (0 : Rat) < 4/5 by norm_num] using h
    · simpa [verified, rows, g, hy] using second_row
  · simpa [verified, rows, g, h4] using h

private theorem adjacent_cover {top low b : Rat} {vs : List Row}
    (hne : low < top)
    (hadj : adjacent top low vs = true) (hl : low ≤ b) (hu : b ≤ top) :
    ∃ v ∈ vs, v.lo ≤ b ∧ b ≤ v.hi := by
  induction vs generalizing low with
  | nil =>
    simp [adjacent] at hadj
    subst low
    exact False.elim (lt_irrefl _ hne)
  | cons v vs ih =>
    simp only [adjacent, Bool.and_eq_true, decide_eq_true_eq] at hadj
    rcases le_or_gt b v.hi with h | h
    · exact ⟨v, List.mem_cons_self, hadj.1.1 ▸ hl, h⟩
    · obtain ⟨w, hw, hwb⟩ := ih (h.trans_le hu) hadj.2 h.le
      exact ⟨w, List.mem_cons_of_mem _ hw, hwb⟩

/-- Every admissible density belongs to an interval with the required signs. -/
theorem signed_row (k : Nat) (hk : 4 ≤ k) (hz : k ≤ 63)
    (y b : Rat) (hl : 0 ≤ b) (hu : b ≤ cap k (height k)) :
    ∃ v ∈ rows k y, v.lo ≤ b ∧ b ≤ v.hi ∧ signs k (g k y) v = true := by
  have h := verified_rows k hk hz y
  simp only [verified, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨_,_,_,_,_,hcap,_⟩ := checks k hk hz
  have hpos : 0 < bmax k := by unfold bmax; split_ifs <;> norm_num
  obtain ⟨v,hv,hlv,huv⟩ := adjacent_cover hpos h.1 hl (hu.trans hcap)
  exact ⟨v,hv,hlv,huv,h.2 v hv⟩

end EK.Finite
