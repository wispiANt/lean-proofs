module

public import CrossBiased.Gap

@[expose] public section
open Finset
namespace CrossBiased
variable {p q : ℝ} {L r s : ℕ}

theorem tail_shifted (L r : ℕ) (p : ℝ) :
    tail L p r = ∑ j ∈ range (L+1), bin L p (r+j) := by
  by_cases hr : r ≤ L
  · unfold tail
    rw [←sum_range_add_sum_Ico _ (show r ≤ L+1 by omega)]
    rw [sum_eq_zero (s := range r) (by
      intro i hi
      rw [if_neg (not_le.mpr (mem_range.mp hi))]),zero_add,sum_Ico_eq_sum_range]
    simp only [Nat.le_add_right,if_true]
    apply sum_subset (range_mono (by omega))
    intro i _ hi
    simp only [mem_range] at hi
    simp [bin,Nat.choose_eq_zero_of_lt (show L < r+i by omega)]
  · exact sum_congr rfl (by
      intro i hi
      have := mem_range.mp hi
      simp [show ¬r ≤ i by omega,bin,Nat.choose_eq_zero_of_lt (show L < r+i by omega)])

theorem bin_pos' (hp : 0 < p) (hp' : p < 1) (hr : r ≤ L) : 0 < bin L p r := by
  have := Nat.choose_pos hr
  have := sub_pos.mpr hp'
  unfold bin atom
  positivity

private theorem hazard_step (hp : 0 < p) (hp' : p < 1) (hq : 0 < q) (hq' : q < 1)
    (hs : s < L) (hr : r ≤ s)
    (h : (q-p)*(L:ℝ) ≤ p*(1-q)*(s-r : ℝ)) :
    bin L q (s+1) * bin L p r ≤ bin L p (r+1) * bin L q s := by
  have a : (q:ℝ)*(1-p)*(L-s)*(r+1) ≤ p*(1-q)*(L-r)*(s+1) := by
    have hh : (r:ℝ)+1 ≤ L := by exact_mod_cast (show r+1 ≤ L by omega)
    have hc : (s:ℝ) ≤ L := by exact_mod_cast hs.le
    have he : (r:ℝ) ≤ s := by exact_mod_cast hr
    have e := mul_le_mul_of_nonneg_right h (show (0:ℝ) ≤ r+1 by positivity)
    by_cases hq'' : p ≤ q
    · have hu := mul_le_mul_of_nonneg_left (show (r:ℝ)+1 ≤ L+1 by linarith)
        (mul_nonneg (mul_nonneg hp.le (sub_nonneg.mpr hq'.le)) (sub_nonneg.mpr he))
      linarith only [hu,e,mul_nonneg (mul_nonneg (sub_nonneg.mpr hq'')
        (Nat.cast_nonneg (α := ℝ) s)) (show (0:ℝ) ≤ r+1 by positivity)]
    · have hu := mul_nonneg (mul_nonneg (sub_nonneg.mpr (le_of_not_ge hq''))
        (sub_nonneg.mpr hc)) (show (0:ℝ) ≤ r+1 by positivity)
      have hv := mul_nonneg (mul_nonneg (mul_nonneg hp.le (sub_nonneg.mpr hq'.le))
        (sub_nonneg.mpr he)) (show (0:ℝ) ≤ L+1 by positivity)
      linarith only [hu,hv]
  have := sub_pos.mpr hp'
  have := sub_pos.mpr hq'
  apply le_of_mul_le_mul_left _ (show 0 < (1-p)*(r+1)*(1-q)*(s+1) by positivity)
  have e := mul_le_mul_of_nonneg_right a
    (mul_pos (bin_pos' hp hp' (hr.trans hs.le)) (bin_pos' hq hq' hs.le)).le
  linear_combination e + (1-p)*(r+1)*bin L p r * bin_step q hs.le -
    (1-q)*(s+1)*bin L q s * bin_step p (hr.trans hs.le)

theorem improve_split (hp : 0 < p) (hp' : p < 1) (hq : 0 < q) (hq' : q < 1)
    (hs : s ≤ L) (hr : r ≤ s)
    (h : (q-p)*(L:ℝ) ≤ p*(1-q)*(s-r : ℝ)) :
    tail L p r * tail L q (s+1) ≤ tail L p (r+1) * tail L q s := by
  rw [split_tail hs,split_tail (hr.trans hs)]
  suffices bin L p r * tail L q s ≤ tail L p r * bin L q s by linarith
  rw [tail_shifted,tail_shifted,mul_sum,sum_mul]
  apply sum_le_sum
  intro j hj
  clear hj
  induction j with
  | zero => simp
  | succ j ih =>
    by_cases e : s+j < L
    · have he := hazard_step hp hp' hq hq' e (show r+j ≤ s+j by omega) (by
        push_cast
        linarith only [h])
      have a := bin_pos' hp hp' (show r+j ≤ L by omega)
      have b := bin_pos' hq hq' e.le
      apply le_of_mul_le_mul_left _ (mul_pos a b)
      have c := bin_pos' hp hp' (show r+j+1 ≤ L by omega)
      have d := bin_pos' hp hp' (show r ≤ L by omega)
      rw [←Nat.add_assoc,←Nat.add_assoc]
      linear_combination (bin L p r * bin L q (s+j))*he +
        (bin L p (r+j+1)*bin L q (s+j))*ih
    · rw [show bin L q (s+j.succ) = 0 by simp [bin,Nat.choose_eq_zero_of_lt (by omega : L < s+j.succ)],
        mul_zero]
      have := sub_pos.mpr hp'
      have := sub_pos.mpr hq'
      unfold bin atom
      positivity

theorem tail_nonneg' (hp : 0 < p) (hp' : p < 1) (L r : ℕ) : 0 ≤ tail L p r := by
  apply sum_nonneg
  intro i hi
  split
  · exact (bin_pos' hp hp' (Nat.le_of_lt_succ (mem_range.mp hi))).le
  exact le_rfl

theorem tail_mono' (hp : 0 < p) (hq : q < 1) (e : p ≤ q) (L r : ℕ) :
    tail L p r ≤ tail L q r := by
  rcases e.eq_or_lt with rfl|e
  · exact le_rfl
  by_cases hr : r ≤ L
  · obtain ⟨x,⟨a,b⟩,h⟩ := tail_slope hr hp hq e
    apply sub_nonneg.mp
    rw [h]
    have := bin_pos' (hp.trans a) (b.trans hq) hr
    have := hp.trans a
    have := sub_pos.mpr e
    positivity
  · unfold tail
    exact le_of_eq (sum_congr rfl (by
      intro i hi
      have := mem_range.mp hi
      simp [show ¬r ≤ i by omega]))

theorem balance_equal {r s : ℕ} (hq : 0 < q) (hq' : q < 1) (hr : r ≤ L) (hs : s ≤ L) :
    tail L q r * tail L q s ≤ tail L q ((r+s)/2) * tail L q ((r+s+1)/2) := by
  by_cases h : r+1 < s
  · have e := improve_split hq hq' hq hq' (show s-1 ≤ L by omega)
      (show r ≤ s-1 by omega) (by
        rw [sub_self,zero_mul]
        exact mul_nonneg (mul_nonneg hq.le (sub_nonneg.mpr hq'.le))
          (sub_nonneg.mpr (by exact_mod_cast (show r ≤ s-1 by omega))))
    rw [Nat.sub_add_cancel (by omega : 1 ≤ s)] at e
    apply e.trans
    rw [show r+s = r+1+(s-1) by omega]
    exact balance_equal hq hq' (by omega) (by omega)
  by_cases e : s < r
  · rw [mul_comm,add_comm r s]
    exact balance_equal hq hq' hs hr
  rw [show (r+s)/2 = r by omega,show (r+s+1)/2 = s by omega]
termination_by 2*(r-s)+(s-r)
decreasing_by all_goals omega
end CrossBiased
