module

public import BalanWang.Kernel

@[expose] public section

/-!
# Conditional disproof of Conjecture 5.2

The construction and disproofs assume `HeilbronnPowerBound`. The implication from the constant bound to the polylogarithmic bound is unconditional.
-/

open Filter Asymptotics

namespace BalanWang

/-- For excess `3`, a Heilbronn power bound gives, for arbitrarily large `n`, matrices with
orthonormal rows and `τ ≥ c n^(-5/2 + η)`. -/
theorem exists_large_tau (h : HeilbronnPowerBound) :
    ∃ η : ℝ, 0 < η ∧ ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, ∃ n : ℕ, m ≤ n ∧ 1 ≤ n ∧
      ∃ F : Matrix (Fin n) (Fin (n + 3)) ℝ, F * F.transpose = 1 ∧ (∀ j, ‖column F j‖ ≤ 1) ∧
        c * (n : ℝ) ^ (-(5 / 2) + η) ≤ tau F := by
  obtain ⟨η, hη, h⟩ := h
  refine ⟨η, hη, 4 ^ (-(5 / 2) : ℝ) / √8, by positivity, fun m => ?_⟩
  obtain ⟨N, hN, p, hp, harea⟩ := h (m + 4)
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 3 := ⟨N - 3, by omega⟩
  have hn : 1 ≤ n := by omega
  have hN0 : (0 : ℝ) < (n + 3 : ℕ) := by positivity
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨F, hF, hcol, htau⟩ := exists_matrix_of_points hn p hp
    (Real.rpow_pos_of_pos hN0 (-2 + η)) harea
  refine ⟨n, by omega, hn, F, hF, hcol, le_trans ?_ htau⟩
  have e : ((n + 3 : ℕ) : ℝ) ^ (-2 + η) / √(8 * (n + 3 : ℕ))
      = ((n + 3 : ℕ) : ℝ) ^ (-(5 / 2) : ℝ) * ((n + 3 : ℕ) : ℝ) ^ η / √8 := by
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow ((n + 3 : ℕ) : ℝ), ← Real.rpow_add hN0,
      mul_comm (√8), ← div_div, ← Real.rpow_sub hN0]
    ring_nf
  rw [e, div_mul_eq_mul_div, Real.rpow_add hn0, ← mul_assoc,
    ← Real.mul_rpow (by norm_num) hn0.le]
  have h4 : ((n + 3 : ℕ) : ℝ) ≤ 4 * n := by exact_mod_cast (show n + 3 ≤ 4 * n by omega)
  have h1 : (n : ℝ) ≤ (n + 3 : ℕ) := by exact_mod_cast (show n ≤ n + 3 by omega)
  gcongr ?_ / _
  exact mul_le_mul (Real.rpow_le_rpow_of_nonpos hN0 h4 (by norm_num))
    (Real.rpow_le_rpow hn0.le h1 hη.le) (by positivity) (by positivity)

/-- The polylog bound fails at `k = 3`, given the Heilbronn power bound. -/
theorem not_polylogBoundAt_three_of_heilbronn (h : HeilbronnPowerBound) :
    ¬ PolylogBoundAt 3 := by
  rintro ⟨q, hq, C, hC, hbound⟩
  obtain ⟨η, hη, c, hc, hF⟩ := exists_large_tau h
  have hlog : (fun n : ℕ => Real.log (n : ℝ) ^ q) =o[atTop] fun n : ℕ => (n : ℝ) ^ η :=
    (isLittleO_log_rpow_rpow_atTop q hη).comp_tendsto tendsto_natCast_atTop_atTop
  have hsmall := (hC.trans_isLittleO hlog).def (half_pos hc)
  obtain ⟨m, hm⟩ := eventually_atTop.1 hsmall
  obtain ⟨n, hmn, hn, F, -, hcol, htau⟩ := hF m
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := htau.trans (hbound n hn F hcol)
  have h2 : ((3 : ℕ) : ℝ) - 1 / 2 = 5 / 2 := by norm_num
  have hp : (0 : ℝ) < (n : ℝ) ^ (5 / 2 : ℝ) := Real.rpow_pos_of_pos hn0 _
  rw [h2, le_div_iff₀ hp, mul_assoc, ← Real.rpow_add hn0] at h1
  have h3 := hm n hmn
  have hpos : (0 : ℝ) < (n : ℝ) ^ η := Real.rpow_pos_of_pos hn0 _
  rw [Real.norm_of_nonneg hpos.le] at h3
  have h4 : (-(5 / 2) + η + 5 / 2 : ℝ) = η := by ring
  rw [h4] at h1
  have h5 := (Real.le_norm_self (C n)).trans h3
  nlinarith

/-- The arXiv form implies the polylog form, for each `k`. -/
theorem ArxivConjectureAt.polylog {k : ℕ} (h : ArxivConjectureAt k) :
    PolylogBoundAt k := by
  obtain ⟨C, hC⟩ := h
  refine ⟨1, one_pos, fun _ => C, ?_, hC⟩
  refine IsBigO.of_bound |C| ?_
  filter_upwards [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1]
    with n hn
  simp only [Function.comp_apply] at hn
  rw [Real.rpow_one, Real.norm_eq_abs, Real.norm_of_nonneg (zero_le_one.trans hn)]
  exact le_mul_of_one_le_right (abs_nonneg C) hn

/-- The polylogarithmic relaxation is false, given the Heilbronn power bound. -/
theorem not_polylogBound_of_heilbronn (h : HeilbronnPowerBound) : ¬ PolylogBound :=
  fun hc => not_polylogBoundAt_three_of_heilbronn h (hc 3 (by norm_num))

/-- The arXiv version is false, given the Heilbronn power bound. -/
theorem not_arxivConjecture_of_heilbronn (h : HeilbronnPowerBound) : ¬ ArxivConjecture :=
  fun hc => not_polylogBoundAt_three_of_heilbronn h (hc 3 (by norm_num)).polylog

end BalanWang
