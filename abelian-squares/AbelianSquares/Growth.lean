module

public import AbelianSquares.Gadget
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Nat.Log

@[expose] public section

/-! From the explicit lengths to every exponent below `log 6 / log 3`. -/

namespace AbelianSquares
open Filter Real

/-- A family of lengths `C * L ^ j` with at least `D ^ j` squares gives the exponent `s` as soon as
`L ^ s < D`. -/
lemma eventually_of_powers {C L D : ℕ} (hC : 1 ≤ C) (hL : 2 ≤ L)
    (h : ∀ j, 1 ≤ j → D ^ j ≤ SQ (C * L ^ j) 2) {s : ℝ} (hs : 0 ≤ s) (hD : (L : ℝ) ^ s < D) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ s ≤ SQ n 2 := by
  have hL0 : (0 : ℝ) < L := by positivity
  have hLs : 0 < (L : ℝ) ^ s := rpow_pos_of_pos hL0 s
  have hr : 1 < (D : ℝ) / (L : ℝ) ^ s := (one_lt_div hLs).2 hD
  obtain ⟨J, hJ⟩ := eventually_atTop.1
    ((tendsto_pow_atTop_atTop_of_one_lt hr).eventually_ge_atTop (((C * L : ℕ) : ℝ) ^ s))
  filter_upwards [eventually_ge_atTop (C * L ^ (max J 1))] with n hn
  have hq : L ^ (max J 1) ≤ n / C := (Nat.le_div_iff_mul_le hC).2 (by rwa [mul_comm])
  have hq0 : n / C ≠ 0 := by have : 0 < L ^ (max J 1) := by positivity
                             omega
  set j := Nat.log L (n / C) with hj
  have hjJ : max J 1 ≤ j := (Nat.le_log_iff_pow_le (by omega) hq0).2 hq
  have h1 : C * L ^ j ≤ n := by
    have := Nat.pow_log_le_self L hq0
    calc _ ≤ C * (n / C) := Nat.mul_le_mul_left _ this
      _ ≤ n := Nat.mul_div_le _ _
  have h2 : n ≤ C * L * L ^ j := by
    have h3 : n / C < L ^ (j + 1) := Nat.lt_pow_succ_log_self (by omega) _
    have h4 := (Nat.div_lt_iff_lt_mul hC).1 h3
    calc n ≤ L ^ (j + 1) * C := h4.le
      _ = _ := by ring
  have h5 : (D : ℝ) ^ j ≤ SQ n 2 := by
    exact_mod_cast (h j (by omega)).trans (SQ_mono_left h1 (by norm_num))
  refine le_trans ?_ h5
  have h6 := hJ j (by omega)
  rw [div_pow, le_div_iff₀ (by positivity)] at h6
  calc (n : ℝ) ^ s ≤ ((C * L * L ^ j : ℕ) : ℝ) ^ s :=
        rpow_le_rpow (by positivity) (by exact_mod_cast h2) hs
    _ = ((C * L : ℕ) : ℝ) ^ s * ((L : ℝ) ^ s) ^ j := by
        rw [Nat.cast_mul, mul_rpow (by positivity) (by positivity), Nat.cast_pow,
          ← rpow_natCast, ← rpow_mul hL0.le, ← rpow_natCast ((L : ℝ) ^ s), ← rpow_mul hL0.le,
          mul_comm (j : ℝ)]
    _ ≤ _ := h6

theorem eventually_binary {s : ℝ} (hs : s < log 6 / log 3) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ s ≤ SQ n 2 := by
  wlog h0 : 0 ≤ s generalizing s
  · have h1 : (0 : ℝ) < log 6 / log 3 := div_pos (log_pos (by norm_num)) (log_pos (by norm_num))
    filter_upwards [this h1 le_rfl, eventually_ge_atTop 1] with n hn hn1
    exact (rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (by linarith)).trans hn
  have h3 : 0 < log 3 := log_pos (by norm_num)
  rw [lt_div_iff₀ h3] at hs
  obtain ⟨m, hm⟩ := exists_nat_gt (s * log 6 / (log 6 - s * log 3))
  rw [div_lt_iff₀ (by linarith)] at hm
  refine eventually_of_powers (C := 4 * 3 ^ m * (6 * 3 ^ m)) (L := 6 * 3 ^ m) (D := 6 ^ m) ?_ ?_ ?_
    h0 ?_
  · exact Nat.one_le_iff_ne_zero.2 (by positivity)
  · have : 1 ≤ 3 ^ m := Nat.one_le_pow _ _ (by norm_num)
    omega
  · intro j hj
    have := explicit_bound m j hj
    rw [pow_mul] at this
    convert this using 2
    ring
  · push_cast
    rw [← log_lt_log_iff (by positivity) (by positivity), log_rpow (by positivity),
      log_mul (by norm_num) (by positivity), log_pow, log_pow]
    linarith

/-- Every exponent below `log 6 / log 3`, for every alphabet with at least two letters. -/
theorem eventually_SQ {σ : ℕ} (hσ : 2 ≤ σ) {s : ℝ} (hs : s < log 6 / log 3) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ s ≤ SQ n σ := by
  filter_upwards [eventually_binary hs] with n hn
  exact hn.trans (by exact_mod_cast SQ_mono_right n (by norm_num) hσ)

lemma one_le_SQ {n σ : ℕ} (hn : 2 ≤ n) (hσ : 2 ≤ σ) : 1 ≤ SQ n σ := by
  have h := le_SQ ([0, 0] : List (Fin 2))
  have h1 : 1 ≤ numSquares ([0, 0] : List (Fin 2)) := by
    rw [numSquares, Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero,
      Set.ncard_pos (squareVectors_finite _)]
    exact ⟨parikh [0], [0], [0], by simp, by simp, List.infix_refl _, rfl, rfl⟩
  exact h1.trans (h.trans ((SQ_mono_left hn (by norm_num)).trans (SQ_mono_right n (by norm_num) hσ)))

/-- The same with a constant and all `n ≥ 2`. (A word of length 1 contains no square.) -/
theorem exists_const {s : ℝ} (hs : s < log 6 / log 3) :
    ∃ c : ℝ, 0 < c ∧ ∀ σ n : ℕ, 2 ≤ σ → 2 ≤ n → c * (n : ℝ) ^ s ≤ SQ n σ := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_binary hs)
  have hb : (1 : ℝ) ≤ ((N : ℝ) + 1) ^ |s| := one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) N])
    (abs_nonneg _)
  refine ⟨(((N : ℝ) + 1) ^ |s|)⁻¹, by positivity, fun σ n hσ hn => ?_⟩
  rw [inv_mul_le_iff₀ (by positivity)]
  rcases le_total N n with h | h
  · have h1 := hN n h
    have h2 : (SQ n 2 : ℝ) ≤ SQ n σ := by exact_mod_cast SQ_mono_right n (by norm_num) hσ
    have h3 : (0 : ℝ) ≤ SQ n σ := Nat.cast_nonneg _
    nlinarith
  · have h1 : (1 : ℝ) ≤ SQ n σ := by exact_mod_cast one_le_SQ hn hσ
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have hnN : (n : ℝ) ≤ N := by exact_mod_cast h
    have h2 : (n : ℝ) ^ s ≤ ((N : ℝ) + 1) ^ |s| :=
      (rpow_le_rpow_of_exponent_le hn1 (le_abs_self s)).trans
        (rpow_le_rpow (by positivity) (by linarith) (abs_nonneg _))
    nlinarith

/-- `log 6 / log 3` is above `8 / 5`. -/
lemma eight_fifths_lt : (8 / 5 : ℝ) < log 6 / log 3 := by
  rw [lt_div_iff₀ (log_pos (by norm_num))]
  have h : log ((3 : ℝ) ^ 8) < log ((6 : ℝ) ^ 5) := log_lt_log (by norm_num) (by norm_num)
  rw [log_pow, log_pow] at h
  push_cast at h
  linarith

end AbelianSquares
