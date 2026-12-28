module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Data.Nat.Factorial.BigOperators
public import Joined.Recover.HitCounts

@[expose] public section

open Finset

namespace Window.Recover

set_option maxHeartbeats 1000000

private theorem abs_log_one_sub_le {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1 / 2) :
    |Real.log (1 - x)| ≤ 2 * x := by
  calc
    _ ≤ x / (1 - x) := by
      simpa [abs_of_nonneg hx] using
        Real.abs_log_sub_add_sum_range_le (show |x| < 1 by rw [abs_of_nonneg hx]; linarith) 0
    _ ≤ 2 * x := (div_le_iff₀ (by linarith)).2 (by nlinarith [mul_nonneg hx (show 0 ≤ 1 - 2*x by linarith)])

theorem avoidance_log : Stmt_10_1_log := by
  refine ⟨6, by norm_num, ?_⟩
  intro N L r hr hNr hL hμ
  have hN : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hNr' : (4 : ℝ) * r ≤ N := by exact_mod_cast hNr
  have hNL' : (4 : ℝ) * L ≤ N := by
    rw [hitMean, div_le_iff₀ hN] at hμ
    by_contra! hn
    have hh := mul_lt_mul_of_pos_left hn hr'
    nlinarith
  have hNL : 4 * L ≤ N := by exact_mod_cast hNL'
  let q := r - 1
  have hq : q + 1 = r := by omega
  have hqR : (q : ℝ) ≤ r := by exact_mod_cast (by omega : q ≤ r)
  let v : ℝ := 1 - (L : ℝ) / N
  let e (i : ℕ) : ℝ := i * (L : ℝ) / (((N : ℝ) - i) * ((N : ℝ) - L))
  have hV : 0 < v := by
    dsimp [v]
    rw [sub_pos, div_lt_one hN]
    linarith
  have hiR (i : ℕ) (hi : i ∈ range q) : (i : ℝ) ≤ r :=
    by exact_mod_cast (by have := mem_range.mp hi; omega : i ≤ r)
  have hden (i : ℕ) (hi : i ∈ range q) :
      (N : ℝ)^2 / 2 ≤ ((N : ℝ) - i) * ((N : ℝ) - L) := by
    have hprod : (3 * (N : ℝ) / 4) * (3 * (N : ℝ) / 4) ≤
        ((N : ℝ) - i) * ((N : ℝ) - L) :=
      mul_le_mul (by linarith [hiR i hi]) (by linarith) (by positivity)
        (by linarith [hiR i hi])
    nlinarith
  have he_bound (i : ℕ) (hi : i ∈ range q) :
      0 ≤ e i ∧ e i ≤ 2 * r * L / (N : ℝ)^2 := by
    have hd := hden i hi
    have hdpos : 0 < ((N : ℝ) - i) * ((N : ℝ) - L) :=
      lt_of_lt_of_le (by positivity) hd
    refine ⟨div_nonneg (by positivity) hdpos.le, ?_⟩
    dsimp [e]
    calc
      _ ≤ ((r : ℝ) * L) / ((N : ℝ)^2 / 2) :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right (hiR i hi) hL'.le)
          (by positivity) hd
      _ = _ := by ring
  have he_half (i : ℕ) (hi : i ∈ range q) : e i ≤ 1 / 2 := by
    refine (he_bound i hi).2.trans ((div_le_iff₀ (by positivity)).2 ?_)
    have hprod : (r : ℝ) * L ≤ ((N : ℝ) / 4) * ((N : ℝ) / 4) :=
      mul_le_mul (by linarith) (by linarith) hL'.le (by positivity)
    nlinarith
  let a : ℝ := 1 - (q : ℝ) / N
  have hq_fraction : 0 ≤ (q : ℝ) / N ∧ (q : ℝ) / N ≤ 1 / 2 :=
    ⟨by positivity, (div_le_iff₀ hN).2 (by linarith)⟩
  have ha : 0 < a := by dsimp [a]; linarith [hq_fraction.2]
  have hμpos : 0 < hitMean N L r := by unfold hitMean; positivity
  have he_pos (i : ℕ) (hi : i ∈ range q) : 0 < 1 - e i := by linarith [he_half i hi]
  have hproduct :
      oneHit N L r = hitMean N L r * v^q * (∏ i ∈ range q, (1 - e i)) / a := by
    rw [oneHit_falling N L r hr hL (by omega) (by omega)]
    rw [Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_prod_range, ← hq,
      prod_range_succ, Nat.cast_mul, Nat.cast_prod, Nat.cast_prod]
    have hNq : ((N - q : ℕ) : ℝ) = N * a := by
      rw [Nat.cast_sub (by omega)]
      dsimp [a]
      field_simp
    have hprod :
        (∏ i ∈ range q, ((N - L - i : ℕ) : ℝ)) /
          (∏ i ∈ range q, ((N - i : ℕ) : ℝ)) =
          v^q * ∏ i ∈ range q, (1 - e i) := by
      rw [← prod_div_distrib, ← (show (∏ _ ∈ range q, v) = v ^ q by simp),
        ← prod_mul_distrib]
      apply prod_congr rfl
      intro i hi
      have hin := mem_range.mp hi
      have hd : (0 : ℝ) < (N : ℝ) - i := by linarith [hiR i hi]
      have hd' : (0 : ℝ) < (N : ℝ) - L := by linarith
      rw [Nat.cast_sub (by omega : i ≤ N - L), Nat.cast_sub (by omega : L ≤ N),
        Nat.cast_sub (by omega : i ≤ N)]
      dsimp [v, e]
      field_simp
      ring
    rw [hNq, Nat.add_sub_cancel q 1, hitMean, mul_assoc (_ / _), ← hprod]
    have hP : (∏ i ∈ range q, ((N - i : ℕ) : ℝ)) ≠ 0 := by
      apply prod_ne_zero_iff.mpr
      intro i hi
      have := mem_range.mp hi
      exact_mod_cast (by omega : N - i ≠ 0)
    field_simp
  have hDifference :
      Real.log (oneHit N L r) - hitLogProfile r (hitMean N L r) =
        (∑ i ∈ range q, Real.log (1 - e i)) - Real.log a := by
    have hv' : 1 - hitMean N L r / (r : ℝ) = v := by
      unfold hitMean v
      field_simp
    have hq' : (q : ℝ) = (r : ℝ) - 1 := by dsimp [q]; rw [Nat.cast_sub (by omega)]; norm_num
    have hprodpos : 0 < ∏ i ∈ range q, (1 - e i) :=
      prod_pos fun i hi => he_pos i hi
    rw [hproduct, hitLogProfile, hv', ← hq',
      Real.log_div (by positivity) ha.ne',
      Real.log_mul (by positivity) hprodpos.ne',
      Real.log_mul hμpos.ne' (by positivity), Real.log_pow,
      Real.log_prod (fun i hi => (he_pos i hi).ne')]
    ring
  rw [hDifference]
  have hs :
      ∑ i ∈ range q, |Real.log (1 - e i)| ≤
        (q : ℝ) * (4 * r * L / (N : ℝ)^2) := by
    have hc : (∑ _ ∈ range q, (4 * r * L / (N : ℝ)^2)) =
        (q : ℝ) * (4 * r * L / (N : ℝ)^2) := by simp
    rw [← hc]
    refine sum_le_sum fun i hi => (abs_log_one_sub_le (he_bound i hi).1 (he_half i hi)).trans ?_
    calc
      _ ≤ 2 * (2 * r * L / (N : ℝ)^2) := by gcongr; exact (he_bound i hi).2
      _ = _ := by ring
  have hlast := abs_log_one_sub_le hq_fraction.1 hq_fraction.2
  calc
    _ ≤ (∑ i ∈ range q, |Real.log (1 - e i)|) + |Real.log a| :=
      (abs_sub _ _).trans (add_le_add (abs_sum_le_sum_abs _ _) le_rfl)
    _ ≤ (q : ℝ) * (4 * r * L / (N : ℝ)^2) + 2 * ((q : ℝ) / N) :=
      add_le_add hs hlast
    _ ≤ (r : ℝ) * (4 * r * L / (N : ℝ)^2) + 2 * ((r : ℝ) / N) := by gcongr
    _ = (4 * hitMean N L r ^ 2 + 2 * hitMean N L r) / L := by
      unfold hitMean
      field_simp
    _ ≤ _ := (div_le_div_iff_of_pos_right hL').2 (by nlinarith [sq_nonneg (hitMean N L r)])

end Window.Recover
