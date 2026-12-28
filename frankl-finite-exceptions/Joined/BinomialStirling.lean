module

public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Joined.BinomialConversion

@[expose] public section

open Real

namespace WindowRanks

private noncomputable def scaledFactorial (n : ℕ) : ℝ :=
  Stirling.stirlingSeq n * Real.sqrt (2 * n)

private theorem scaledFactorial_eq (n : ℕ) (hn : 0 < n) :
    scaledFactorial n = (n.factorial : ℝ) / ((n : ℝ) / Real.exp 1)^n := by
  unfold scaledFactorial Stirling.stirlingSeq
  have hroot : 0 < Real.sqrt (2 * (n : ℝ)) := by
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    positivity
  field_simp [hroot.ne']

/-- At its binomial mean the exponential factorial terms cancel exactly.
Both k and l are positive, with m = k+l and p = k/m. -/
theorem endpointAtom_at_mean_stirling (k l : ℕ) (hk : 0 < k) (hl : 0 < l) :
    endpointAtom (k + l) k ((k : ℝ) / (k + l)) =
      (Stirling.stirlingSeq (k + l) * Real.sqrt (2 * ((k + l : ℕ) : ℝ))) /
        ((Stirling.stirlingSeq k * Real.sqrt (2 * k)) *
          (Stirling.stirlingSeq l * Real.sqrt (2 * l))) := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hl' : 0 < (l : ℝ) := by exact_mod_cast hl
  have hpos : 0 < (k : ℝ) + l := by positivity
  have hcom : 1 - (k : ℝ) / (k + l) = (l : ℝ) / (k + l) := by
    field_simp
    ring
  change endpointAtom (k + l) k ((k : ℝ) / (k + l)) =
    scaledFactorial (k + l) / (scaledFactorial k * scaledFactorial l)
  rw [scaledFactorial_eq _ (by omega), scaledFactorial_eq _ hk, scaledFactorial_eq _ hl]
  unfold endpointAtom
  rw [hcom, Nat.add_sub_cancel_left]
  have hfac : (((k + l).factorial : ℕ) : ℝ) =
      (((k + l).choose k : ℕ) : ℝ) * (k.factorial : ℝ) * (l.factorial : ℝ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (n := k + l) (k := k) (by omega)
    rw [Nat.add_sub_cancel_left] at h
    exact_mod_cast h.symm
  rw [hfac, Nat.cast_add, pow_add _ k l]
  simp only [div_pow]
  field_simp

private theorem stirlingSeq_bounds : ∃ lo hi : ℝ, 0 < lo ∧ 0 < hi ∧
    ∀ n : ℕ, 0 < n → lo ≤ Stirling.stirlingSeq n ∧ Stirling.stirlingSeq n ≤ hi := by
  obtain ⟨lo, hlo, hb⟩ := Stirling.stirlingSeq'_bounded_by_pos_constant
  refine ⟨lo, Stirling.stirlingSeq 1, hlo, Stirling.stirlingSeq'_pos 0, ?_⟩
  intro n hn
  have he : n - 1 + 1 = n := by omega
  have hlow := hb (n - 1)
  have hhigh := Stirling.stirlingSeq'_antitone (show 0 ≤ n - 1 by omega)
  simpa [Function.comp_apply, he] using And.intro hlow hhigh

/-- Universal two-sided bounds for the central binomial atom, for
positive k no larger than the complementary count. -/
theorem endpointAtom_mean_bounds : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ k l : ℕ, 0 < k → k ≤ l →
      c ≤ endpointAtom (k + l) k ((k : ℝ) / (k + l)) * Real.sqrt k ∧
      endpointAtom (k + l) k ((k : ℝ) / (k + l)) * Real.sqrt k ≤ C := by
  obtain ⟨lo, hi, hlo, hhi, hst⟩ := stirlingSeq_bounds
  refine ⟨lo / (hi * hi * Real.sqrt 2), hi / (lo * lo), by positivity, by positivity, ?_⟩
  intro k l hk hkl
  have hl : 0 < l := hk.trans_le hkl
  have hm : 0 < k + l := by omega
  have hrk : 0 < Real.sqrt k := Real.sqrt_pos.mpr (by exact_mod_cast hk)
  have hrl : 0 < Real.sqrt l := Real.sqrt_pos.mpr (by exact_mod_cast hl)
  have ht : 0 < Real.sqrt (2 : ℝ) := by positivity
  have hA := hst (k + l) hm
  have hK := hst k hk
  have hL := hst l hl
  have hLo : Real.sqrt (l : ℝ) ≤ Real.sqrt ((k + l : ℕ) : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast (show l ≤ k + l by omega))
  have hHi : Real.sqrt ((k + l : ℕ) : ℝ) ≤ Real.sqrt 2 * Real.sqrt (l : ℝ) := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt (by exact_mod_cast (show k + l ≤ 2 * l by omega))
  rw [endpointAtom_at_mean_stirling k l hk hl]
  have heq :
      Stirling.stirlingSeq (k + l) * Real.sqrt (2 * ((k + l : ℕ) : ℝ)) /
        ((Stirling.stirlingSeq k * Real.sqrt (2 * k)) *
          (Stirling.stirlingSeq l * Real.sqrt (2 * l))) * Real.sqrt k =
      (Stirling.stirlingSeq (k + l) /
        (Stirling.stirlingSeq k * Stirling.stirlingSeq l)) *
        (Real.sqrt ((k + l : ℕ) : ℝ) / (Real.sqrt 2 * Real.sqrt l)) := by
    simp only [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hpk : 0 < Stirling.stirlingSeq k := hlo.trans_le hK.1
    have hpl : 0 < Stirling.stirlingSeq l := hlo.trans_le hL.1
    field_simp [hpk.ne', hpl.ne', hrk.ne', hrl.ne', ht.ne']
  rw [heq]
  have hden : 0 < Stirling.stirlingSeq k * Stirling.stirlingSeq l :=
    mul_pos (hlo.trans_le hK.1) (hlo.trans_le hL.1)
  have hLratio : lo / (hi * hi) ≤
      Stirling.stirlingSeq (k + l) / (Stirling.stirlingSeq k * Stirling.stirlingSeq l) :=
    div_le_div₀ (hlo.trans_le hA.1).le hA.1 hden (mul_le_mul hK.2 hL.2 (hlo.trans_le hL.1).le hhi.le)
  have hHratio : Stirling.stirlingSeq (k + l) / (Stirling.stirlingSeq k * Stirling.stirlingSeq l) ≤
      hi / (lo * lo) :=
    div_le_div₀ hhi.le hA.2 (mul_pos hlo hlo)
      (mul_le_mul hK.1 hL.1 hlo.le (hlo.trans_le hK.1).le)
  have hLow : 1 / Real.sqrt 2 ≤
      Real.sqrt ((k + l : ℕ) : ℝ) / (Real.sqrt 2 * Real.sqrt l) := by
    have h := div_le_div_of_nonneg_right hLo (mul_nonneg ht.le hrl.le)
    have heq' : Real.sqrt (l : ℝ) / (Real.sqrt 2 * Real.sqrt (l : ℝ)) = 1 / Real.sqrt 2 := by
      field_simp
    rwa [heq'] at h
  have hHigh : Real.sqrt ((k + l : ℕ) : ℝ) / (Real.sqrt 2 * Real.sqrt l) ≤ 1 :=
    (div_le_one (mul_pos ht hrl)).mpr hHi
  constructor
  · have he' : lo / (hi * hi * Real.sqrt 2) = lo / (hi * hi) * (1 / Real.sqrt 2) := by ring
    rw [he']
    exact mul_le_mul hLratio hLow (by positivity)
      (div_nonneg (hlo.trans_le hA.1).le hden.le)
  · simpa only [mul_one] using
      mul_le_mul hHratio hHigh (by positivity) (by positivity)

/-- Central lower atom bound in terms of the population and its count. -/
theorem endpointAtom_mean_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ m k : ℕ, 0 < k → 2 * k ≤ m →
      c ≤ endpointAtom m k ((k : ℝ) / m) * Real.sqrt k := by
  obtain ⟨c, _, hc, _, h⟩ := endpointAtom_mean_bounds
  refine ⟨c, hc, fun m k hk hkm => ?_⟩
  have hh := (h k (m - k) hk (by omega)).1
  have he : k + (m - k) = m := by omega
  rw [← Nat.cast_add, he] at hh
  exact hh

end WindowRanks
