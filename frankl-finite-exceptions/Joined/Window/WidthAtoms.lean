module

public import Mathlib.Data.Nat.Choose.Cast
public import Joined.Window.RankLog

@[expose] public section

open Finset

namespace Window

noncomputable def binomialAtom (m k : ℕ) (p : ℝ) : ℝ :=
  (m.choose k : ℝ) * p^k * (1 - p)^(m - k)

/-- Exact one-step binomial atom comparison used in §21.2.
The population increases by `r + 1` and the rank increases by one. -/
theorem binomial_atom_step (m k r : ℕ) (hk : k ≤ m) {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    binomialAtom (m + (r + 1)) (k + 1) p / binomialAtom m k p =
      ((m + 1).ascFactorial (r + 1) : ℝ) * p * (1 - p)^r /
        (((k : ℝ) + 1) * ((m - k + 1).ascFactorial r : ℝ)) := by
  have hmk : m + (r + 1) - (k + 1) = m - k + r := by omega
  have hk' : k + 1 ≤ m + (r + 1) := by omega
  have hmp : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  have hkp : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hf : (0 : ℝ) < (m - k).factorial := by exact_mod_cast Nat.factorial_pos (m - k)
  have h₁ : (0 : ℝ) < 1 - p := sub_pos.mpr hp.2
  have hA : (0 : ℝ) < ((m - k + 1).ascFactorial r : ℝ) := by
    exact_mod_cast Nat.ascFactorial_pos (m - k) r
  unfold binomialAtom
  rw [Nat.cast_choose ℝ hk', Nat.cast_choose ℝ hk, hmk,
    ← Nat.factorial_mul_ascFactorial (m - k) r, ← Nat.factorial_mul_ascFactorial m (r + 1),
    Nat.factorial_succ, pow_succ p, pow_add (1 - p)]
  push_cast
  have hkp' : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  field_simp [hmp.ne', hkp.ne', hf.ne', hp.1.ne', h₁.ne', hA.ne', hkp'.ne']

/-- Linear cancellation when replacing the side's sampling rate by `1/r`.
The estimate is uniform in the step length. -/
theorem log_rate_distortion (r : ℕ) (hr : 2 ≤ r) {z : ℝ} (hz : |z| ≤ 1 / 2) :
    |Real.log (1 + z) + ((r : ℝ) - 1) * Real.log (1 - z / ((r : ℝ) - 1))| ≤ 4 * |z|^2 := by
  let h := (r : ℝ) - 1
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hh : 1 ≤ h := by dsimp [h]; linarith
  have hhp : 0 < h := zero_lt_one.trans_le hh
  have h0 : |-(z / h)| ≤ 1 / 2 := by
    rw [abs_neg, abs_div, abs_of_pos hhp]
    exact (div_le_self (abs_nonneg _) hh).trans hz
  have hErr₁ := log_one_add_error hz
  have hErr₂ := log_one_add_error h0
  rw [abs_neg, abs_div, abs_of_pos hhp, ← sub_eq_add_neg] at hErr₂
  have he :
      Real.log (1 + z) + h * Real.log (1 - z / h) =
        (Real.log (1 + z) - z) + h * (Real.log (1 - z / h) - -(z / h)) := by
    rw [mul_sub, mul_neg, mul_comm h (z / h), div_mul_cancel₀ _ hhp.ne']
    ring
  change |Real.log (1 + z) + h * Real.log (1 - z / h)| ≤ _
  rw [he]
  calc
    _ ≤ |Real.log (1 + z) - z| + |h * (Real.log (1 - z / h) - -(z / h))| := abs_add_le _ _
    _ ≤ 2 * |z|^2 + h * (2 * (|z| / h)^2) := by
      rw [abs_mul, abs_of_pos hhp]
      exact add_le_add hErr₁ (mul_le_mul_of_nonneg_left hErr₂ hhp.le)
    _ = 2 * |z|^2 + (2 * |z|^2) / h := by field_simp
    _ ≤ _ := by
      have hf := div_le_self (show 0 ≤ 2 * |z|^2 by positivity) hh
      linarith only [hf]


theorem atom_update_rate_comparison (m k r : ℕ) (hk : k ≤ m) (hr : 1 ≤ r)
    {z : ℝ} (hz : |z| ≤ 1/2) :
    let p := 1 / ((r : ℝ) + 1)
    let q := (1 + z) / ((r : ℝ) + 1)
    |Real.log (binomialAtom (m + (r + 1)) (k + 1) q / binomialAtom m k q) -
      Real.log (binomialAtom (m + (r + 1)) (k + 1) p / binomialAtom m k p)| ≤
      4 * |z|^2 := by
  let p := 1 / ((r : ℝ) + 1)
  let q := (1 + z) / ((r : ℝ) + 1)
  have hr₁ : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hrpos : (0 : ℝ) < r := by linarith
  have hR : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  obtain ⟨hz₁, hz₂⟩ := abs_le.mp hz
  have hp : p ∈ Set.Ioo (0 : ℝ) 1 := ⟨div_pos zero_lt_one hR, (div_lt_one hR).mpr (by linarith)⟩
  have hq : q ∈ Set.Ioo (0 : ℝ) 1 := ⟨div_pos (by linarith) hR, (div_lt_one hR).mpr (by linarith)⟩
  let A := ((m + 1).ascFactorial (r + 1) : ℝ)
  let D := ((k : ℝ) + 1) * ((m - k + 1).ascFactorial r : ℝ)
  have hA : 0 < A := by unfold A; exact_mod_cast Nat.ascFactorial_pos m (r + 1)
  have hDr : (0 : ℝ) < ((m - k + 1).ascFactorial r : ℝ) := by
    exact_mod_cast Nat.ascFactorial_pos (m - k) r
  have hD : 0 < D := mul_pos (by positivity) hDr
  have hqEq : q = p * (1 + z) := by unfold p q; ring
  have hqEq' : 1 - q = (1 - p) * (1 - z / r) := by
    unfold p q
    field_simp
    ring
  have hzpos : 0 < 1 + z := by linarith
  have hzpos' : 0 < 1 - z / r := sub_pos.mpr ((div_lt_one hrpos).mpr (by linarith))
  have hRate := log_rate_distortion (r + 1) (by omega) hz
  have eR : ((r + 1 : ℕ) : ℝ) - 1 = r := by push_cast; ring
  rw [eR] at hRate
  dsimp only
  rw [binomial_atom_step m k r hk hq, binomial_atom_step m k r hk hp]
  change |Real.log (A * q * (1 - q)^r / D) - Real.log (A * p * (1 - p)^r / D)| ≤ _
  have hDiff {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
      Real.log (A * x * (1 - x)^r / D) =
        Real.log A + Real.log x + (r : ℝ) * Real.log (1 - x) - Real.log D := by
    rw [Real.log_div (by have := hx.1; have := sub_pos.mpr hx.2; positivity) hD.ne',
      Real.log_mul (mul_pos hA hx.1).ne' (pow_pos (sub_pos.mpr hx.2) _).ne',
      Real.log_mul hA.ne' hx.1.ne', Real.log_pow]
  rw [hDiff hq, hDiff hp, hqEq', hqEq,
    Real.log_mul hp.1.ne' hzpos.ne', Real.log_mul (sub_pos.mpr hp.2).ne' hzpos'.ne']
  have he :
      Real.log A + (Real.log p + Real.log (1 + z)) +
        (r : ℝ) * (Real.log (1 - p) + Real.log (1 - z / r)) - Real.log D -
      (Real.log A + Real.log p + (r : ℝ) * Real.log (1 - p) - Real.log D) =
        Real.log (1 + z) + (r : ℝ) * Real.log (1 - z/r) := by ring
  rwa [he]


private theorem abs_log_one_add_le {x : ℝ} (hx : |x| ≤ 1/2) :
    |Real.log (1 + x)| ≤ 2 * |x| := by
  have he := log_one_add_error hx
  have hh := abs_add_le (Real.log (1 + x) - x) x
  rw [sub_add_cancel] at hh
  nlinarith only [he, hh, mul_le_mul_of_nonneg_left hx (abs_nonneg x)]

/-- A population/rank step at the original side's sampling rate costs O(1/k). -/
theorem mean_atom_step_log_bound (m k r : ℕ) (hk : 0 < k) (hkm : 2*k ≤ m)
    (hRate : ((r : ℝ) + 1) * ((k : ℝ) / m) ≤ 2) :
    let p := (k : ℝ) / m
    |Real.log (binomialAtom (m + (r + 1)) (k + 1) p / binomialAtom m k p)| ≤ 18 / (k : ℝ) := by
  let p := (k : ℝ) / m
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hk₁ : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkm' : k ≤ m := by omega
  have hm : (0 : ℝ) < m := by exact_mod_cast hk.trans_le hkm'
  have hmK : (k : ℝ) + k ≤ m := by exact_mod_cast (show k + k ≤ m by omega)
  have hU : (0 : ℝ) < (m - k : ℕ) := by exact_mod_cast (show 0 < m - k by omega)
  have hp : 0 < p := div_pos hk' hm
  have hp₁ : p ≤ 1/2 := (div_le_iff₀ hm).mpr (by linarith)
  have hpI : p ∈ Set.Ioo 0 1 := ⟨hp, hp₁.trans_lt (by norm_num)⟩
  let Q (i : ℕ) : ℝ := p * ((i : ℝ) + 1) / ((m - k : ℕ) + (i : ℝ) + 1)
  let z := (((r : ℝ) + 1) * p - 1) / ((k : ℝ) + 1)
  have hkr : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hz₀ : |((r : ℝ) + 1) * p - 1| ≤ 1 :=
    abs_le.mpr ⟨by linarith [mul_nonneg (show 0 ≤ (r : ℝ) + 1 by positivity) hp.le], by linarith⟩
  have hz₁ : |z| ≤ (1 : ℝ) / ((k : ℝ) + 1) := by
    unfold z
    rw [abs_div, abs_of_pos hkr]
    exact div_le_div_of_nonneg_right hz₀ hkr.le
  have hz : |z| ≤ 1 / 2 := hz₁.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
  have hzp : 0 < 1 + z := by linarith [(abs_le.mp hz).1]
  have hQ₀ (i : ℕ) : 0 ≤ Q i := by unfold Q; positivity
  have hQ₁ (i : ℕ) : Q i ≤ 1/2 := by
    refine (show Q i ≤ p from ?_).trans hp₁
    unfold Q
    apply (div_le_iff₀ (by positivity : 0 < ((m - k : ℕ) : ℝ) + i + 1)).mpr
    nlinarith only [mul_nonneg hp.le hU.le]
  have hQp (i : ℕ) : 0 < 1 - Q i := by linarith [hQ₁ i]
  have hQEq (i : ℕ) : 1 - Q i =
      ((1 - p) * ((m : ℝ) + i + 1)) / (((m - k : ℕ) : ℝ) + i + 1) := by
    have he : p * m = k := div_mul_cancel₀ _ hm.ne'
    have se : ((m - k : ℕ) : ℝ) = m - (k : ℝ) := Nat.cast_sub hkm'
    unfold Q
    rw [sub_div' (by positivity : (((m - k : ℕ) : ℝ) + i + 1) ≠ 0)]
    congr 1
    nlinarith only [he, se]
  have hzEq : 1 + z = (((m : ℝ) + r + 1) * p) / ((k : ℝ) + 1) := by
    have he : p * m = k := div_mul_cancel₀ _ hm.ne'
    unfold z
    apply (eq_div_iff hkr.ne').mpr
    rw [add_mul, one_mul, div_mul_cancel₀ _ hkr.ne']
    nlinarith only [he]
  have hprod : (∏ i ∈ range r, (1 - Q i)) =
      ((1-p)^r * ((m + 1).ascFactorial r : ℝ)) / ((m - k + 1).ascFactorial r : ℝ) := by
    simp_rw [hQEq, prod_div_distrib, prod_mul_distrib, prod_const, card_range,
      Nat.ascFactorial_eq_prod_range, Nat.cast_prod, Nat.cast_add, Nat.cast_one]
    simp_rw [add_right_comm _ (_ : ℝ) 1]
  change |Real.log (binomialAtom (m + (r + 1)) (k + 1) p / binomialAtom m k p)| ≤ _
  rw [binomial_atom_step m k r hkm' hpI, Nat.ascFactorial_succ, Nat.cast_mul, Nat.cast_add,
    Nat.cast_add, Nat.cast_one]
  have hD : (0 : ℝ) < (m - k + 1).ascFactorial r := by
    exact_mod_cast Nat.ascFactorial_pos (m-k) r
  have hFact : ((m : ℝ) + 1 + r) * ((m + 1).ascFactorial r : ℝ) * p * (1 - p)^r /
      (((k : ℝ) + 1) * ((m - k + 1).ascFactorial r : ℝ)) =
      (1+z) * ∏ i ∈ range r, (1 - Q i) := by
    rw [hzEq, hprod, div_mul_div_comm]
    congr 1
    ring
  rw [hFact, Real.log_mul hzp.ne' (prod_pos fun i _ => hQp i).ne',
    Real.log_prod (fun i _ => (hQp i).ne')]
  have hlog (i : ℕ) : |Real.log (1 - Q i)| ≤ 2 * Q i := by
    have e := abs_log_one_add_le (x := -Q i) (by simpa [abs_of_nonneg (hQ₀ i)] using hQ₁ i)
    simpa [abs_of_nonneg (hQ₀ i), sub_eq_add_neg] using e
  have hQsmall (i : ℕ) (hi : i ∈ range r) : Q i ≤ 2 / (m - k : ℕ) := by
    have hi' : (i : ℝ) + 1 ≤ (r : ℝ) + 1 := by
      exact_mod_cast (Nat.add_le_add_right (mem_range.mp hi).le 1)
    have ht : p * ((i : ℝ) + 1) ≤ 2 :=
      (mul_le_mul_of_nonneg_left hi' hp.le).trans (by convert hRate using 1; ring)
    unfold Q
    exact (div_le_div_of_nonneg_right ht (by positivity)).trans
      (div_le_div_of_nonneg_left (by norm_num) hU (by linarith : (↑(m - k) : ℝ) ≤ ↑(m - k) + i + 1))
  have hsum : (∑ i ∈ range r, |Real.log (1 - Q i)|) ≤ 16 / (k : ℝ) := by
    calc
      _ ≤ ∑ _i ∈ range r, (4 : ℝ) / (m - k : ℕ) := by
        apply sum_le_sum
        intro i hi
        have h := hQsmall i hi
        calc
          _ ≤ 2 * Q i := hlog i
          _ ≤ _ := by
            calc
              _ ≤ (2 : ℝ) * (2 / (m - k : ℕ)) := mul_le_mul_of_nonneg_left h (by norm_num)
              _ = _ := by ring
      _ = 4 * (r : ℝ) / (m - k : ℕ) := by rw [sum_const, card_range, nsmul_eq_mul]; ring
      _ ≤ _ := by
        apply (div_le_div_iff₀ hU hk').mpr
        have ht := (div_le_iff₀ hm).mp (show ((r : ℝ)+1) * (k : ℝ) / m ≤ 2 by
          rw [mul_div_assoc]; exact hRate)
        rw [Nat.cast_sub hkm']
        nlinarith only [ht, hmK, hk']
  calc
    _ ≤ |Real.log (1+z)| + |∑ i ∈ range r, Real.log (1 - Q i)| := abs_add_le _ _
    _ ≤ 2 * |z| + ∑ i ∈ range r, |Real.log (1 - Q i)| :=
      add_le_add (abs_log_one_add_le hz) (abs_sum_le_sum_abs _ _)
    _ ≤ _ := by
      have ht : |z| ≤ 1 / (k : ℝ) := hz₁.trans (one_div_le_one_div_of_le hk' (by linarith))
      calc
        _ ≤ 2 * (1 / (k : ℝ)) + 16 / (k : ℝ) := add_le_add (mul_le_mul_of_nonneg_left ht (by norm_num)) hsum
        _ = _ := by ring

end Window
