module

public import DegreeRatio.Disproof
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-! The logarithm of the excess, uniformly for `r ≥ 4` and `n ≥ 8r`. -/

open Finset
open scoped Nat
namespace DegreeRatio

/-- A seed system fitting `n ≥ 8r`, where `r = m+3`. -/
lemma exists_seed {n m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) (hkm : k ≤ m) (hkn : 4 * (m + 3) * k ≤ n)
    (hn : 8 * (m + 3) ≤ n) : ∃ N D, Good m N D ∧ N + 3 * (m + 1) + 1 ≤ n ∧
      k ! ^ (m / k) * k ^ (m % k) ≤ D := by
  have ha : 1 ≤ m / k := (Nat.one_le_div_iff (by omega)).2 hkm
  obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le' ha
  have hb := Nat.mod_lt m (by omega : k > 0)
  have hdiv := Nat.div_add_mod m k
  rw [hc] at hdiv ⊢
  generalize m % k = b at *
  obtain ⟨D1, hD1, h1⟩ := (good_el hk).maj c
  obtain ⟨N, D, hN, hD, h2⟩ := h1.raise_many b
  have hmk : (c + 1) * k + b = m := by rw [mul_comm]; exact hdiv
  rw [hmk] at h2 hN
  refine ⟨N, D, h2, ?_, le_trans (Nat.mul_le_mul hD1 (Nat.pow_le_pow_left ?_ b)) hD⟩
  · have hch : 2 * (k + 1).choose 2 = (k + 1) * k := by
      rw [Nat.choose_two_right, Nat.add_sub_cancel]
      exact Nat.mul_div_cancel' (by simpa [mul_comm] using (Nat.even_mul_succ_self k).two_dvd)
    have h3 : (2 * c + 1) * (k + 1).choose 2 ≤ m * (k + 1) := by
      calc (2 * c + 1) * (k + 1).choose 2 ≤ (2 * (c + 1)) * (k + 1).choose 2 :=
            Nat.mul_le_mul_right _ (by omega)
        _ = ((c + 1) * k) * (k + 1) := by
            rw [mul_comm 2, mul_assoc, hch]; ring
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
    have h4 : (b + 1) * m ≤ k * m := Nat.mul_le_mul_right _ hb
    nlinarith
  · nlinarith

lemma log_factorial_ge (k : ℕ) (hk : 1 ≤ k) : (k : ℝ) * Real.log k - k ≤ Real.log (k ! : ℝ) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hf : (0 : ℝ) < k ! := by exact_mod_cast Nat.factorial_pos k
  have h := Real.log_le_log (by positivity) (Real.pow_div_factorial_le_exp (k : ℝ) hk0.le k)
  rw [Real.log_exp, Real.log_div (by positivity) hf.ne', Real.log_pow] at h
  linarith

lemma log_two_lt : Real.log 2 < 0.7 := lt_trans Real.log_two_lt_d9 (by norm_num)

lemma log_three_lt : Real.log 3 < 1.2 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h := Real.exp_one_gt_d9
  have h2 : Real.exp 1 * (1 + 0.2) ≤ Real.exp 1.2 := by
    rw [show (1.2 : ℝ) = 1 + 0.2 by norm_num, Real.exp_add]
    gcongr
    linarith [Real.add_one_le_exp (0.2 : ℝ)]
  linarith

/-- The seed bound in logarithmic form. -/
lemma log_seed {m k D : ℕ} (hk : 1 ≤ k) (hD : k ! ^ (m / k) * k ^ (m % k) ≤ D) :
    (m : ℝ) * Real.log k - m ≤ Real.log D := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hf : (0 : ℝ) < k ! := by exact_mod_cast Nat.factorial_pos k
  have h1 : Real.log ((k ! : ℝ) ^ (m / k) * (k : ℝ) ^ (m % k)) ≤ Real.log D :=
    Real.log_le_log (by positivity) (by exact_mod_cast hD)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h1
  have h2 := mul_le_mul_of_nonneg_left (log_factorial_ge k hk)
    (Nat.cast_nonneg (m / k) : (0 : ℝ) ≤ _)
  have h3 : (m : ℝ) = k * (m / k : ℕ) + (m % k : ℕ) := by exact_mod_cast (Nat.div_add_mod m k).symm
  have h4 : (0 : ℝ) ≤ (m % k : ℕ) := Nat.cast_nonneg _
  generalize ((m / k : ℕ) : ℝ) = a at *
  generalize ((m % k : ℕ) : ℝ) = b at *
  rw [h3]
  nlinarith

lemma excess_lower {n m : ℕ} (hm : 1 ≤ m) (hn : 8 * (m + 3) ≤ n) :
    0 < E n (m + 3) ∧
    ((m : ℝ) + 3) * Real.log (min ((m : ℝ) + 3) ((n : ℝ) / (m + 3))) - 4 * (m + 3)
      ≤ Real.log (E n (m + 3)) := by
  set k := min m (n / (4 * (m + 3))) with hkdef
  have hq : 2 ≤ n / (4 * (m + 3)) := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  have hk : 1 ≤ k := le_min hm (by omega)
  have hkn : 4 * (m + 3) * k ≤ n :=
    (Nat.mul_le_mul_left _ (min_le_right _ _)).trans (Nat.mul_div_le _ _)
  obtain ⟨N, D, hG, hN, hD⟩ := exists_seed hm hk (min_le_left _ _) hkn hn
  have hE := hG.excess hm hN (by omega)
  have hD0 : (0 : ℝ) < D := by
    have : 0 < k ! ^ (m / k) * k ^ (m % k) := by have := Nat.factorial_pos k; positivity
    exact_mod_cast this.trans_le hD
  have hpos : 0 < (D : ℝ) * (m + 1) ^ 3 / 3 := by positivity
  refine ⟨hpos.trans_le hE, le_trans ?_ (Real.log_le_log hpos hE)⟩
  rw [Real.log_div (by positivity) (by norm_num), Real.log_mul (by positivity) (by positivity),
    Real.log_pow]
  have hs := log_seed hk hD
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hn' : 8 * ((m : ℝ) + 3) ≤ n := by exact_mod_cast hn
  have hnr : 8 ≤ (n : ℝ) / (m + 3) := (le_div_iff₀ (by positivity)).2 hn'
  set t := min ((m : ℝ) + 3) ((n : ℝ) / (m + 3)) with ht
  have ht0 : 0 < t := lt_min (by positivity) (by linarith)
  have htr : t ≤ (m : ℝ) + 3 := min_le_left _ _
  have hkt : t / 8 ≤ k := by
    rcases min_choice m (n / (4 * (m + 3))) with h | h
    · rw [hkdef, h]; linarith
    · rw [hkdef, h]
      have h1 : (n : ℝ) / ((4 * (m + 3) : ℕ) : ℝ) < (n / (4 * (m + 3)) : ℕ) + 1 := by
        rw [div_lt_iff₀ (by positivity)]
        have := Nat.lt_mul_div_succ n (by omega : 0 < 4 * (m + 3))
        rw [mul_comm] at this
        exact_mod_cast this
      have h2 : (n : ℝ) / ((4 * (m + 3) : ℕ) : ℝ) = (n : ℝ) / (m + 3) / 4 := by
        push_cast; rw [div_div]; ring_nf
      have h3 : t ≤ (n : ℝ) / (m + 3) := min_le_right _ _
      rw [h2] at h1
      linarith
  have l1 : Real.log t - 3 * Real.log 2 ≤ Real.log k := by
    have := Real.log_le_log (by positivity) hkt
    rw [Real.log_div ht0.ne' (by norm_num), show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow] at this
    exact_mod_cast this
  have l2 : Real.log t - Real.log 2 ≤ Real.log ((m : ℝ) + 1) := by
    rw [← Real.log_div ht0.ne' (by norm_num)]
    exact Real.log_le_log (by positivity) (by linarith)
  have l3 := log_two_lt
  have l4 := log_three_lt
  push_cast
  nlinarith

lemma excess_upper {n r : ℕ} (hr : 4 ≤ r) (hn : 8 * r ≤ n) (hE : 0 < E n r) :
    Real.log (E n r) ≤ (r : ℝ) * Real.log (min (r : ℝ) ((n : ℝ) / r)) + r := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hrn : (r : ℝ) ≤ n := by exact_mod_cast (by omega : r ≤ n)
  have hn0 : (0 : ℝ) < n := hr0.trans_le hrn
  rcases le_total (r : ℝ) ((n : ℝ) / r) with h | h
  · rw [min_eq_left h]
    have h1 : E n r ≤ (r : ℝ) ^ r := by
      have := M_le_aux (by omega : 2 ≤ r) (by omega : 2 * r ≤ n)
      unfold E; linarith
    have := Real.log_le_log hE h1
    rw [Real.log_pow] at this
    linarith
  · rw [min_eq_right h]
    have hf : (0 : ℝ) < r ! := by exact_mod_cast Nat.factorial_pos r
    have h1 : E n r ≤ (n : ℝ) ^ r / r ! := by
      have h2 := M_le_choose (by omega : 2 ≤ r) (by omega : 2 * r ≤ n)
      have h3 : (n.choose r : ℝ) ≤ (n : ℝ) ^ r / r ! := Nat.choose_le_pow_div r n
      unfold E; linarith
    have h2 := Real.log_le_log hE h1
    rw [Real.log_div (by positivity) hf.ne', Real.log_pow] at h2
    have h3 := log_factorial_ge r (by omega)
    rw [Real.log_div hn0.ne' hr0.ne']
    linarith

lemma excess_log_aux {n r : ℕ} (hr : 4 ≤ r) (hn : 8 * r ≤ n) :
    0 < E n r ∧
    (r : ℝ) * Real.log (min (r : ℝ) ((n : ℝ) / r)) - 4 * r ≤ Real.log (E n r) ∧
    Real.log (E n r) ≤ (r : ℝ) * Real.log (min (r : ℝ) ((n : ℝ) / r)) + r := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 3 ≤ r)
  obtain ⟨h1, h2⟩ := excess_lower (by omega : 1 ≤ m) hn
  exact ⟨h1, by push_cast; exact h2, excess_upper hr hn h1⟩

end DegreeRatio
