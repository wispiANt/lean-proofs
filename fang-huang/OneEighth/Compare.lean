module
public import OneEighth.Krawtchouk

@[expose] public section
/-! Comparison of the truncated score with the subcube, given the level constraints. -/
namespace FangHuang
open Finset

theorem kr_abs_le (j e m : ℕ) : |kr j e m| ≤ (j+e).choose m := by
  induction j generalizing m with
  | zero => rw [kr_zero_left, zero_add, abs_of_nonneg (by positivity)]
  | succ j ih =>
    rcases m with _ | m
    · simp
    rw [kr_succ_left, show j+1+e = (j+e)+1 by omega, Nat.choose_succ_succ]
    push_cast
    have h1 := ih (m+1)
    have h2 := ih m
    have := abs_sub (kr j e (m+1)) (kr j e m)
    linarith

theorem kr_one (e m : ℕ) : kr 1 e m * (e+1) = ((e:ℤ)+1-2*m) * (e+1).choose m := by
  rcases m with _ | m
  · simp
  rw [kr_succ_left, kr_zero_left, kr_zero_left]
  have h1 := choose_down e m
  have h2 := choose_up e m
  push_cast
  linear_combination h2 - h1

/-- Every level from two on, against its uniform bound. -/
theorem lam_bound (N m i : ℕ) (hN : 4 ≤ N) (hi : i ≤ N) (y q : ℝ)
    (hq : q * N = N - 2*m) (hy : y = |q|) (hy1 : y ≤ 1) :
    (lam (N+2) (m+1) (i+2) : ℝ) ≤ N.choose m * (1+y)/2 + N.choose m * (1-y)/2 * (-1)^(i+2) +
      (if i+2 = 3 then (q-y) * N.choose m else 0) +
      (if i+2 = N+2 then (if Odd N ∧ Even m then (1-y) * N.choose m else 0) else 0) := by
  have hC : (0 : ℝ) ≤ N.choose m := by positivity
  have hN0 : (0 : ℝ) < N := by positivity
  have hy0 : 0 ≤ y := hy ▸ abs_nonneg q
  have hlast : (0 : ℝ) ≤
      (if i+2 = N+2 then (if Odd N ∧ Even m then (1-y) * N.choose m else 0) else 0) := by
    split
    · split
      · exact mul_nonneg (by linarith) hC
      · exact le_rfl
    · exact le_rfl
  rw [lam_two_add N m i hi]
  rcases Nat.even_or_odd i with he | ho
  · have h1 : ((-1 : ℝ))^(i+2) = 1 := by rw [pow_add, he.neg_one_pow]; norm_num
    rw [h1, ite_eq_right (show ¬ i+2 = 3 by intro h; obtain ⟨k, hk⟩ := he; omega)]
    have h := (le_abs_self _).trans (kr_abs_le i (N-i) m)
    rw [show i + (N-i) = N by omega] at h
    have : (kr i (N-i) m : ℝ) ≤ N.choose m := by exact_mod_cast h
    linarith
  · have h1 : ((-1 : ℝ))^(i+2) = -1 := by rw [pow_add, ho.neg_one_pow]; norm_num
    rw [h1]
    by_cases hi1 : i = 1
    · subst hi1
      rw [ite_eq_left (by norm_num)]
      have h := kr_one (N-1) m
      have hc : ((N-1 : ℕ) : ℤ) + 1 = N := by omega
      rw [hc, show N-1+1 = N by omega] at h
      have h' : (kr 1 (N-1) m : ℝ) * N = (N - 2*m) * N.choose m := by exact_mod_cast h
      have : (kr 1 (N-1) m : ℝ) = q * N.choose m := by
        apply mul_right_cancel₀ hN0.ne'
        rw [h', ← hq]; ring
      rw [this]; linarith
    rw [ite_eq_right (show ¬ i+2 = 3 by omega)]
    rcases hi.eq_or_lt with h | h
    · subst h
      rw [ite_eq_left rfl, Nat.sub_self, kr_zero_right]
      rcases Nat.even_or_odd m with hm | hm
      · rw [ite_eq_left ⟨ho, hm⟩, hm.neg_one_pow]; push_cast; linarith
      · rw [ite_eq_right (fun h => (Nat.not_even_iff_odd.mpr hm) h.2), hm.neg_one_pow]
        push_cast
        have := mul_nonneg hy0 hC
        linarith
    · have hb := kr_bound i (N-i-1) ho m
      rw [show N-i-1+1 = N-i by omega, show i+(N-i-1)+1 = N by omega] at hb
      have hb' : |(kr i (N-i) m : ℝ)| * N ≤ |(N : ℝ) - 2*m| * N.choose m := by exact_mod_cast hb
      rw [← hq, abs_mul, abs_of_pos hN0, ← hy] at hb'
      have : |(kr i (N-i) m : ℝ)| ≤ y * N.choose m := by
        refine le_of_mul_le_mul_right ?_ hN0
        linarith
      have := (le_abs_self _).trans this
      linarith

/-- The score excess over the subcube. -/
theorem excess (N m : ℕ) (hN : 4 ≤ N) (hm : m ≤ N) (w : ℕ → ℝ) (hw : ∀ j, 0 ≤ w j) (h0 : w 0 = 1)
    (tot : ∑ j ∈ range (N+2+1), w j = 8) (τ : ℝ)
    (hτ : ∑ j ∈ range (N+2+1), (-1)^j * w j = τ) (y q b : ℝ)
    (hq : q * N = N - 2*m) (hy : y = |q|)
    (hb : b = if Odd N ∧ Even m then w (N+2) else 0) :
    ∑ j ∈ range (N+2+1), (lam (N+2) (m+1) j : ℝ) * w j ≤
      lam (N+2) (m+1) 0 + 3 * lam (N+2) (m+1) 1 + 3 * lam (N+2) (m+1) 2 + lam (N+2) (m+1) 3 +
      (N.choose m * ((1-y) * (τ/2 + b) - (1-y) * (3 - w 1) + (y-q) * (1 - w 3)) -
        2 * (∑ i ∈ range m, (N.choose i : ℝ)) * (3 - w 1)) := by
  have hN0 : (0 : ℝ) < N := by positivity
  have hy1 : y ≤ 1 := by
    have : y * N ≤ 1 * N := by
      rw [hy, ← abs_of_pos hN0, ← abs_mul, abs_of_pos hN0, hq, abs_le]
      have : (m : ℝ) ≤ N := by exact_mod_cast hm
      have : (0 : ℝ) ≤ m := by positivity
      constructor <;> linarith
    exact le_of_mul_le_mul_right this hN0
  set C : ℝ := (N.choose m : ℝ) with hC
  let g : ℕ → ℝ := fun j => C * (1+y)/2 + C * (1-y)/2 * (-1)^j +
      (if j = 0 then (lam (N+2) (m+1) 0 : ℝ) - C else 0) +
      (if j = 1 then (lam (N+2) (m+1) 1 : ℝ) - y * C else 0) +
      (if j = 3 then (q-y) * C else 0) +
      (if j = N+2 then (if Odd N ∧ Even m then (1-y) * C else 0) else 0)
  have pt : ∀ j ∈ range (N+2+1), (lam (N+2) (m+1) j : ℝ) * w j ≤ g j * w j := by
    intro j hj
    refine mul_le_mul_of_nonneg_right ?_ (hw j)
    have hj := mem_range.mp hj
    rcases j with _ | _ | i
    · simp only [g]; norm_num; linarith
    · simp only [g]; norm_num; linarith
    · have := lam_bound N m i hN (by omega) y q hq hy hy1
      simp only [g]
      rw [ite_eq_right (show ¬ i+1+1 = 0 by omega), ite_eq_right (show ¬ i+1+1 = 1 by omega)]
      linarith
  refine (sum_le_sum pt).trans (le_of_eq ?_)
  have pick (k : ℕ) (hk : k < N+2+1) (c : ℝ) :
      ∑ j ∈ range (N+2+1), (if j = k then c else 0) * w j = c * w k := by
    simp_rw [ite_mul, zero_mul]
    rw [sum_ite_eq' , ite_eq_left (mem_range.mpr hk)]
  have e : ∑ j ∈ range (N+2+1), g j * w j = C * (1+y)/2 * 8 + C * (1-y)/2 * τ +
      ((lam (N+2) (m+1) 0 : ℝ) - C) * w 0 + ((lam (N+2) (m+1) 1 : ℝ) - y * C) * w 1 +
      (q-y) * C * w 3 + (if Odd N ∧ Even m then (1-y) * C else 0) * w (N+2) := by
    simp only [g, add_mul, sum_add_distrib]
    rw [pick 0 (by omega), pick 1 (by omega), pick 3 (by omega), pick (N+2) (by omega),
      ← mul_sum, tot, ← hτ, mul_sum]
    congr 5
    · refine sum_congr rfl fun j _ => by ring
  have l1 : (lam (N+2) (m+1) 1 : ℝ) = C + 2 * ∑ i ∈ range m, (N.choose i : ℝ) := by
    rw [lam_one]; push_cast; rfl
  have l2 : (lam (N+2) (m+1) 2 : ℝ) = C := by
    rw [show 2 = 0+2 by rfl, lam_two_add N m 0 (by omega), kr_zero_left]; push_cast; rfl
  have l3 : (lam (N+2) (m+1) 3 : ℝ) = q * C := by
    rw [show 3 = 1+2 by rfl, lam_two_add N m 1 (by omega)]
    have h := kr_one (N-1) m
    have hc : ((N-1 : ℕ) : ℤ) + 1 = N := by omega
    rw [hc, show N-1+1 = N by omega] at h
    have h' : (kr 1 (N-1) m : ℝ) * N = (N - 2*m) * N.choose m := by exact_mod_cast h
    apply mul_right_cancel₀ hN0.ne'
    rw [h', ← hq]; ring
  have hb' : (if Odd N ∧ Even m then (1-y) * C else 0) * w (N+2) = (1-y) * C * b := by
    rw [hb]; split <;> ring
  rw [e, hb', h0, l2, l3, l1]
  ring

end FangHuang
