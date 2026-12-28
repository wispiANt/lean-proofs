module

public import FixedProof.LargeT.Weights
public import Mathlib.Analysis.SpecialFunctions.Stirling

@[expose] public section

open Finset Real
namespace LargeT

/-- the main term of Stirling's formula -/
noncomputable def stir (n : ℕ) : ℝ := √n * (n / exp 1) ^ n

theorem stir_pos {n : ℕ} (h : 0 < n) : 0 < stir n := by unfold stir; positivity

theorem stirling_two : ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ n : ℕ, 0 < n →
    a * stir n ≤ n.factorial ∧ (n.factorial : ℝ) ≤ b * stir n := by
  have key : ∀ n : ℕ, 0 < n → (n.factorial : ℝ) = Stirling.stirlingSeq n * √2 * stir n := by
    intro n hn
    unfold Stirling.stirlingSeq stir
    rw [sqrt_mul (by norm_num)]
    have : (0:ℝ) < n := by exact_mod_cast hn
    field_simp
  refine ⟨√π * √2, exp 1 / √2 * √2, by positivity, by positivity, fun n hn => ?_⟩
  rw [key n hn]
  have h1 := Stirling.sqrt_pi_le_stirlingSeq hn.ne'
  have h2 : Stirling.stirlingSeq n ≤ exp 1 / √2 := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have := Stirling.stirlingSeq'_antitone (Nat.zero_le m)
    simpa using this
  have := (stir_pos hn).le
  constructor <;> gcongr

theorem rel_pow_le {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) (j : ℕ) : (y / x) ^ j ≤ exp (j * (y / x - 1)) := by
  rw [mul_comm, exp_mul, rpow_natCast]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  have := add_one_le_exp (y / x - 1)
  linarith

/-- the entropy factor -/
noncomputable def ent (N : ℕ) (p : ℝ) (j i : ℕ) : ℝ := (N * p / j) ^ j * (N * (1 - p) / i) ^ i

theorem ent_le {N j i : ℕ} {p : ℝ} (h0 : 0 < p) (h1 : p < 1) (hj : 0 < j) (hi : 0 < i) (hN : j + i = N) :
    ent N p j i ≤ 1 := by
  have h2 : 0 < 1 - p := by linarith
  have e1 : (0:ℝ) < j := by exact_mod_cast hj
  have e2 : (0:ℝ) < i := by exact_mod_cast hi
  have e3 : (j:ℝ) + i = N := by exact_mod_cast hN
  unfold ent
  have a1 := rel_pow_le e1 (y := N * p) (by positivity) j
  have a2 := rel_pow_le e2 (y := N * (1 - p)) (by positivity) i
  calc _ ≤ exp (j * (N * p / j - 1)) * exp (i * (N * (1 - p) / i - 1)) := by gcongr
    _ = 1 := by
      rw [← exp_add, exp_eq_one_iff]
      field_simp; linear_combination -e3

theorem le_ent {N j i : ℕ} {p : ℝ} (h0 : 0 < p) (h1 : p < 1) (hj : 0 < j) (hi : 0 < i) (hN : j + i = N) :
    exp (-((j - N * p) ^ 2 / (N * p * (1 - p)))) ≤ ent N p j i := by
  have h2 : 0 < 1 - p := by linarith
  have e1 : (0:ℝ) < j := by exact_mod_cast hj
  have e2 : (0:ℝ) < i := by exact_mod_cast hi
  have e3 : (j:ℝ) + i = N := by exact_mod_cast hN
  have e4 : (0:ℝ) < N := by linarith
  have a1 := rel_pow_le (x := N * p) (by positivity) e1.le j
  have a2 := rel_pow_le (x := N * (1 - p)) (by positivity) e2.le i
  have hp : 0 < ent N p j i := by unfold ent; positivity
  rw [exp_neg, inv_le_comm₀ (exp_pos _) hp]
  calc (ent N p j i)⁻¹ = (j / (N * p)) ^ j * (i / (N * (1 - p))) ^ i := by
        unfold ent; rw [mul_inv, ← inv_pow, ← inv_pow, inv_div, inv_div]
    _ ≤ exp (j * (j / (N * p) - 1)) * exp (i * (i / (N * (1 - p)) - 1)) := by gcongr
    _ = _ := by
      rw [← exp_add]; congr 1
      have : (i:ℝ) = N - j := by linarith
      rw [this]; field_simp; ring

theorem bin_eq {N j i : ℕ} {p : ℝ} (hN : j + i = N) :
    bin N p j = N.factorial / (j.factorial * i.factorial) * (p ^ j * (1 - p) ^ i) := by
  have h : N.choose j * j.factorial * i.factorial = N.factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (show j ≤ N by omega)
    rwa [show N - j = i by omega] at this
  have h' : (N.choose j : ℝ) = N.factorial / (j.factorial * i.factorial) := by
    rw [eq_div_iff (by positivity)]
    have : (N.choose j : ℝ) * j.factorial * i.factorial = N.factorial := by exact_mod_cast h
    linarith
  unfold bin
  rw [h', show N - j = i by omega]; ring

theorem stir_ratio {N j i : ℕ} {p : ℝ} (hj : 0 < j) (hi : 0 < i) (hN : j + i = N) :
    stir N / (stir j * stir i) * (p ^ j * (1 - p) ^ i) = √(N / (j * i)) * ent N p j i := by
  have e1 : (0:ℝ) < j := by exact_mod_cast hj
  have e2 : (0:ℝ) < i := by exact_mod_cast hi
  have e4 : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  unfold stir ent
  rw [sqrt_div e4.le, sqrt_mul e1.le]
  simp only [div_pow, mul_pow]
  have : (N:ℝ) ^ N = N ^ j * N ^ i := by rw [← hN, pow_add]
  have h2 : exp 1 ^ N = exp 1 ^ j * exp 1 ^ i := by rw [← hN, pow_add]
  rw [this, h2]
  have := (sqrt_pos.mpr e1).ne'
  have := (sqrt_pos.mpr e2).ne'
  field_simp

/-- **Lemma 3(i)** -/
theorem bin_upper {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ p : ℝ, c ≤ p → p ≤ 1 - c → ∀ N j : ℕ, bin N p j ≤ C / √(N + 1) := by
  obtain ⟨a, b, ha, hb, hS⟩ := stirling_two
  -- the tail constant: √(N+1) exp(-κ N) is bounded
  obtain ⟨K, hK, hK2⟩ : ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, √((N:ℝ) + 1) * exp (-(c ^ 2 / 16) * N) ≤ K := by
    refine ⟨16 / c ^ 2 + 1, by positivity, fun N => ?_⟩
    have h1 : √((N:ℝ) + 1) ≤ N + 1 := by
      have : (0:ℝ) ≤ N := by positivity
      rw [sqrt_le_left (by positivity)]; nlinarith
    have h2 : exp (-(c ^ 2 / 16) * N) ≤ 1 := by
      rw [exp_le_one_iff]; have : (0:ℝ) ≤ N := by positivity
      nlinarith [sq_nonneg c, mul_nonneg (sq_nonneg c) this]
    have h3 : (N:ℝ) * exp (-(c ^ 2 / 16) * N) ≤ 16 / c ^ 2 := by
      have h4 := add_one_le_exp (c ^ 2 / 16 * N)
      rw [neg_mul, exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (exp_pos _) (by positivity)]
      nlinarith
    calc _ ≤ (N + 1) * exp (-(c ^ 2 / 16) * N) := by gcongr
      _ ≤ _ := by nlinarith
  refine ⟨K + b / a ^ 2 * (4 / c), by positivity, fun p hp hp' N j => ?_⟩
  have p0 : 0 < p := by linarith
  have p1 : p < 1 := by linarith
  have hc1 : c ≤ 1 / 2 := by linarith
  have hs : (0:ℝ) < √(N + 1) := by positivity
  -- small atoms on both sides
  have low : ∀ q : ℝ, c ≤ q → q < 1 → ∀ l : ℕ, (l:ℝ) < c * N / 2 → bin N q l ≤ K / √(N + 1) := by
    intro q hq hq1 l hl
    have h1 := bin_mul_pow (v := exp (-(c/4))) (by linarith : 0 ≤ q) hq1.le (exp_pos _).le N l
    have h2 : 1 - q + q * exp (-(c/4)) ≤ exp (-(q * (c/4)) + q * (c/4)^2) := by
      have h3 : exp (-(c/4)) ≤ 1 - c/4 + (c/4)^2 := by
        have := abs_exp_sub_one_sub_id_le (x := -(c/4)) (by rw [abs_neg, abs_of_pos] <;> linarith)
        have := (abs_le.mp this).2
        nlinarith
      have h4 := add_one_le_exp (-(q * (c/4)) + q * (c/4)^2)
      nlinarith
    have h5 : (1 - q + q * exp (-(c/4))) ^ N ≤ exp (N * (-(q * (c/4)) + q * (c/4)^2)) := by
      rw [exp_nat_mul]
      exact pow_le_pow_left₀ (by have := exp_pos (-(c/4)); nlinarith) h2 _
    have h6 : bin N q l ≤ exp (N * (-(q * (c/4)) + q * (c/4)^2)) * exp (c/4 * l) := by
      have h7 := h1.trans h5
      rw [← exp_nat_mul] at h7
      have h8 : bin N q l = (bin N q l * exp (l * -(c/4))) * exp (c/4 * l) := by
        rw [mul_assoc, ← exp_add]; simp [mul_comm]
      rw [h8]; gcongr
    rw [le_div_iff₀ hs]
    refine le_trans ?_ (hK2 N)
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left (h6.trans ?_) hs.le
    rw [← exp_add]
    apply exp_le_exp.mpr
    have hN : (0:ℝ) ≤ N := by positivity
    have e1 : (N:ℝ) * (-(q * (c/4)) + q * (c/4)^2) ≤ N * (-(c * (c/4)) + c * (c/4)^2) := by
      refine mul_le_mul_of_nonneg_left ?_ hN
      nlinarith [mul_nonneg (sub_nonneg.mpr hq) (by nlinarith : (0:ℝ) ≤ c/4 - (c/4)^2)]
    nlinarith [mul_nonneg hN (sq_nonneg c), mul_nonneg hN (by positivity : (0:ℝ) ≤ c^3),
      mul_nonneg (mul_nonneg hN (sq_nonneg c)) (by linarith : (0:ℝ) ≤ 1/2 - c)]
  have hC : (0:ℝ) ≤ b / a ^ 2 * (4 / c) := by positivity
  by_cases hjN : N < j
  · unfold bin; rw [Nat.choose_eq_zero_of_lt hjN]
    simp only [Nat.cast_zero, zero_mul]; positivity
  obtain ⟨i, hi⟩ : ∃ i, j + i = N := ⟨N - j, by omega⟩
  have hiN : (j:ℝ) + i = N := by exact_mod_cast hi
  by_cases h1 : (j:ℝ) < c * N / 2
  · refine (low p hp p1 j h1).trans ?_
    gcongr; linarith
  by_cases h2 : (i:ℝ) < c * N / 2
  · have : bin N p j = bin N (1 - p) i := by
      rw [bin_eq hi, bin_eq (show i + j = N by omega)]; ring
    rw [this]
    refine (low (1 - p) (by linarith) (by linarith) i h2).trans ?_
    gcongr; linarith
  push Not at h1 h2
  by_cases hN0 : N = 0
  · subst hN0
    have e : √(((0:ℕ):ℝ) + 1) = 1 := by simp
    have := hK2 0
    rw [e] at this ⊢
    simp only [Nat.cast_zero, mul_zero, exp_zero, mul_one] at this
    have := bin_le_one p0.le p1.le 0 j
    linarith
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hj0 : 0 < j := by
    have : (0:ℝ) < j := lt_of_lt_of_le (by positivity) h1
    exact_mod_cast this
  have hi0 : 0 < i := by
    have : (0:ℝ) < i := lt_of_lt_of_le (by positivity) h2
    exact_mod_cast this
  have j0 : (0:ℝ) < j := by exact_mod_cast hj0
  have i0 : (0:ℝ) < i := by exact_mod_cast hi0
  have h1p : 0 < 1 - p := by linarith
  have main : bin N p j ≤ b / a ^ 2 * √(N / (j * i)) := by
    calc bin N p j = N.factorial / (j.factorial * i.factorial) * (p ^ j * (1 - p) ^ i) := bin_eq hi
      _ ≤ (b * stir N) / ((a * stir j) * (a * stir i)) * (p ^ j * (1 - p) ^ i) := by
        have := (hS N (by omega)).2
        have := (hS j hj0).1
        have := (hS i hi0).1
        have := stir_pos hj0
        have := stir_pos hi0
        have : 0 < stir N := stir_pos (by omega)
        gcongr
      _ = b / a ^ 2 * (stir N / (stir j * stir i) * (p ^ j * (1 - p) ^ i)) := by
        have := (stir_pos hj0).ne'
        have := (stir_pos hi0).ne'
        field_simp
      _ = b / a ^ 2 * (√(N / (j * i)) * ent N p j i) := by rw [stir_ratio hj0 hi0 hi]
      _ ≤ b / a ^ 2 * √(N / (j * i)) := by
        have := ent_le p0 p1 hj0 hi0 hi
        have h9 : √((N:ℝ) / (j * i)) * ent N p j i ≤ √(N / (j * i)) * 1 := by gcongr
        rw [mul_one] at h9; gcongr
  have h3 : √((N:ℝ) / (j * i)) ≤ (4 / c) / √(N + 1) := by
    rw [le_div_iff₀ hs, ← sqrt_mul (by positivity), sqrt_le_left (by positivity)]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), div_pow, div_mul_eq_mul_div,
      le_div_iff₀ (by positivity)]
    have : (c * N / 2) * (c * N / 2) ≤ j * i := by gcongr
    nlinarith [mul_nonneg (sq_nonneg c) (by nlinarith : (0:ℝ) ≤ N * N - N)]
  calc bin N p j ≤ b / a ^ 2 * √(N / (j * i)) := main
    _ ≤ b / a ^ 2 * ((4 / c) / √(N + 1)) := by gcongr
    _ = (b / a ^ 2 * (4 / c)) / √(N + 1) := by ring
    _ ≤ _ := by gcongr; linarith

/-- **Lemma 3(ii)** -/
theorem bin_lower {c D : ℝ} (hc : 0 < c) (hD : 0 < D) :
    ∃ c' : ℝ, 0 < c' ∧ ∃ N₀ : ℕ, ∀ p : ℝ, c ≤ p → p ≤ 1 - c → ∀ N j : ℕ, N₀ ≤ N → |(j:ℝ) - N * p| ≤ D →
      j ≤ N ∧ c' / √(N + 1) ≤ bin N p j := by
  obtain ⟨a, b, ha, hb, hS⟩ := stirling_two
  refine ⟨a / b ^ 2 * exp (-(D ^ 2 / c ^ 2)), by positivity, ⌈(D + 1) / c⌉₊ + 1, fun p hp hp' N j hN hj => ?_⟩
  have p0 : 0 < p := by linarith
  have p1 : p < 1 := by linarith
  have h1p : 0 < 1 - p := by linarith
  have hN1 : (D + 1) / c + 1 ≤ N := by
    have := Nat.le_ceil ((D + 1) / c)
    have h2 : ((⌈(D + 1) / c⌉₊ + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hN
    push_cast at h2; linarith
  have hN0 : (1:ℝ) ≤ N := by have : 0 < (D + 1) / c := by positivity
                             linarith
  have hN2 : D + 1 ≤ c * N := by
    have : (D + 1) / c ≤ N := by linarith
    rw [div_le_iff₀ hc] at this; linarith
  obtain ⟨g1, g2⟩ := abs_le.mp hj
  have e1 : c * N ≤ N * p := by nlinarith
  have e2 : c * N ≤ N * (1 - p) := by nlinarith
  have j1 : (1:ℝ) ≤ j := by linarith
  have j2 : (j:ℝ) + 1 ≤ N := by linarith
  have hjN : j + 1 ≤ N := by exact_mod_cast j2
  have hj0 : 0 < j := by exact_mod_cast (by linarith : (0:ℝ) < j)
  refine ⟨by omega, ?_⟩
  obtain ⟨i, hi⟩ : ∃ i, j + i = N := ⟨N - j, by omega⟩
  have hi0 : 0 < i := by omega
  have j0 : (0:ℝ) < j := by exact_mod_cast hj0
  have i0 : (0:ℝ) < i := by exact_mod_cast hi0
  have hiN : (j:ℝ) + i = N := by exact_mod_cast hi
  have h3 : exp (-(D ^ 2 / c ^ 2)) ≤ ent N p j i := by
    refine le_trans (exp_le_exp.mpr ?_) (le_ent p0 p1 hj0 hi0 hi)
    rw [neg_le_neg_iff]
    refine div_le_div₀ (by positivity) (sq_le_sq' g1 g2) (by positivity) ?_
    calc c ^ 2 ≤ p * (1 - p) := by rw [sq]; exact mul_le_mul hp (by linarith) hc.le p0.le
      _ ≤ N * p * (1 - p) := by rw [mul_assoc]; exact le_mul_of_one_le_left (by positivity) hN0
  have h4 : 1 / √((N:ℝ) + 1) ≤ √(N / (j * i)) := by
    rw [div_le_iff₀ (by positivity), ← sqrt_mul (by positivity), one_le_sqrt, div_mul_eq_mul_div,
      one_le_div (by positivity)]
    have : (j:ℝ) * i ≤ N * N := by gcongr <;> linarith
    nlinarith
  calc _ = a / b ^ 2 * (1 / √((N:ℝ) + 1) * exp (-(D ^ 2 / c ^ 2))) := by ring
    _ ≤ a / b ^ 2 * (√(N / (j * i)) * ent N p j i) := by gcongr
    _ = a / b ^ 2 * (stir N / (stir j * stir i) * (p ^ j * (1 - p) ^ i)) := by rw [stir_ratio hj0 hi0 hi]
    _ = (a * stir N) / ((b * stir j) * (b * stir i)) * (p ^ j * (1 - p) ^ i) := by
        have := (stir_pos hj0).ne'
        have := (stir_pos hi0).ne'
        field_simp
    _ ≤ N.factorial / (j.factorial * i.factorial) * (p ^ j * (1 - p) ^ i) := by
        have := (hS N (by omega)).1
        have := (hS j hj0).2
        have := (hS i hi0).2
        have := (stir_pos hj0).le
        have : 0 ≤ b * stir j := by positivity
        gcongr
    _ = bin N p j := (bin_eq hi).symm

end LargeT
