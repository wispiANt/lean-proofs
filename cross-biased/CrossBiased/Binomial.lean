module

public import CrossBiased.Means

@[expose] public section

open Finset
noncomputable section
namespace CrossBiased

def bin (s : ℕ) (p : ℝ) (i : ℕ) := (s.choose i : ℝ)*atom s p i

theorem bin_step {i s : ℕ} (p : ℝ) (hi : i ≤ s) :
    (1-p)*((i : ℝ)+1)*bin s p (i+1) = p*((s : ℝ)-i)*bin s p i := by
  rcases hi.eq_or_lt with rfl|h
  · simp [bin]
  have he : (s.choose (i+1) : ℝ) * ((i : ℝ)+1) = (s.choose i : ℝ) * ((s : ℝ)-i) := by
    simpa [Nat.cast_sub hi] using congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq s i)
  unfold bin atom
  rw [show s-i = s-(i+1)+1 by omega,pow_succ p,pow_succ (1-p)]
  linear_combination (p^i*(1-p)^(s-(i+1))*p*(1-p)) * he

def potential (s k : ℕ) (p r : ℝ) (i : ℕ) :=
  let w := (i : ℝ)-k
  if k ≤ i then ((1-p)*i*w + w*(w-1-2*r)^2/3)*bin s p i else 0

theorem bin_nonneg (s i : ℕ) {p : ℝ} (hp : 0 < p) (hp' : p < 1/2) :
    0 ≤ bin s p i := mul_nonneg (by positivity) (atom_pos hp hp' _ _).le

theorem bin_decreases {i s : ℕ} {p : ℝ} (hp : 0 < p) (hp' : p < 1/2)
    (hi : i ≤ s) (h : s*p ≤ (i : ℝ)) : bin s p (i+1) ≤ bin s p i := by
  have : 0 < 1-p := by linarith
  apply le_of_mul_le_mul_left _ (show 0 < (1-p)*((i : ℝ)+1) by positivity)
  rw [bin_step p hi]
  exact mul_le_mul_of_nonneg_right (by linarith) (bin_nonneg _ _ hp hp')

/-- The binomial recurrence and a telescoping square give the truncated
variance estimate together, without introducing conditional distributions. -/
theorem potential_step {i k s : ℕ} {p : ℝ} (hp : 0 < p) (hp' : p < 1/2)
    (hi : i ≤ s) (hk : s*p ≤ (k : ℝ)) (r : ℝ) :
    (if k ≤ i then
      (((k : ℝ)-s*p+p+(8*r+1)/3)*(i-k : ℝ) - p*(s-k : ℝ) - 4*r^2/3)*bin s p i
      else 0) ≤ potential s k p r i - potential s k p r (i+1) := by
  unfold potential
  dsimp only
  by_cases h : k ≤ i
  · rw [if_pos h,if_pos h,if_pos (by omega),Nat.cast_add_one]
    have hw : 0 ≤ (i : ℝ)-k := sub_nonneg.mpr (by exact_mod_cast h)
    have he := mul_le_mul_of_nonneg_left (bin_decreases hp hp' hi (by linarith))
      (show 0 ≤ ((i : ℝ)-k+1)*((i : ℝ)-k-2*r)^2/3 by positivity)
    linear_combination he + ((i : ℝ)-k+1) * bin_step p hi
  · rw [if_neg h,if_neg h]
    split
    · have : k = i+1 := by omega
      subst k
      simp
    · simp

theorem truncated_ineq {k s : ℕ} {p : ℝ} (hp : 0 < p) (hp' : p < 1/2)
    (hk : s*p ≤ (k : ℝ)) (r : ℝ) :
    (∑ i ∈ range (s+1), if k ≤ i then
      (((k : ℝ)-s*p+p+(8*r+1)/3)*(i-k : ℝ) - p*(s-k : ℝ) - 4*r^2/3)*bin s p i
      else 0) ≤ 0 := by
  apply le_trans (sum_le_sum (fun i hi => potential_step hp hp'
    (Nat.le_of_lt_succ (mem_range.mp hi)) hk r))
  rw [sum_range_sub']
  have h₀ : potential s k p r 0 = 0 := by
    by_cases h : k = 0
    · simp [potential,h]
    · simp [potential,h]
  rw [h₀]
  simp [potential,bin]
end CrossBiased
