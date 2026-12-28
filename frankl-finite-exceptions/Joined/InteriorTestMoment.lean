module

public import Mathlib.Data.Nat.Factorial.Cast
public import Joined.AlternatingTest
public import Joined.InteriorBalance

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowSlices

/-- The normalized second moment of a single pair difference is bounded
below by four fifths of its block sampling fraction. -/
theorem pair_test_moment_lower {α : Type*} [DecidableEq α] {I : Finset α} {k : ℕ}
    (f : Fin 1 × Bool ↪ α) (hf : ∀ a, f a ∈ I) (hk : 0 < k) (hkI : k < I.card)
    (hfrac : (k : ℝ)/I.card ≤ 3/5) :
    (4/5) * ((k : ℝ)/I.card) ≤ Last.Lev.ms I k (alternatingTest f) := by
  rw [alternatingTest_second_moment f hf hkI.le (by omega)]
  simp only [pow_one,Nat.descFactorial_one,Nat.cast_descFactorial_two,Nat.reduceMul]
  rw [Nat.cast_sub hkI.le]
  have hI : (1:ℝ) < I.card := by exact_mod_cast (show 1 < I.card by omega)
  have hK : 0 < (k : ℝ) := by exact_mod_cast hk
  have hpos : 0 < (I.card : ℝ) * ((I.card : ℝ)-1) := by positivity
  have hr := (div_le_iff₀ (show 0 < (I.card : ℝ) by linarith)).mp hfrac
  rw [le_div_iff₀ hpos]
  have h' : ((4/5) * ((k : ℝ)/I.card)) * ((I.card : ℝ) * ((I.card : ℝ)-1)) =
      (4/5)*(k : ℝ)*((I.card : ℝ)-1) := by field_simp
  rw [h']
  nlinarith only [mul_le_mul_of_nonneg_left hr hK.le,hK]

/-- Parent-scale bound for the alternating test, uniform in the sampling
fraction for ranks large enough to contain the distinguished pairs. -/
theorem alternating_test_moment_upper {α : Type*} [DecidableEq α]
    {I : Finset α} {k i : ℕ} (f : Fin i × Bool ↪ α) (hf : ∀ a, f a ∈ I)
    (hk : k+k ≤ I.card) (hi : i+i ≤ k) (hI : 0 < I.card) :
    Last.Lev.ms I k (alternatingTest f) ≤ (8 * ((k : ℝ)/I.card))^i := by
  rw [alternatingTest_second_moment f hf (by omega) (by omega)]
  have hK : (k.descFactorial i : ℝ) ≤ (k : ℝ)^i := by exact_mod_cast k.descFactorial_le_pow i
  have hM : ((I.card-k).descFactorial i : ℝ) ≤ (I.card : ℝ)^i := by
    exact_mod_cast ((I.card-k).descFactorial_le_pow i).trans
      (Nat.pow_le_pow_left (Nat.sub_le _ _) _)
  have hD : ((I.card : ℝ)/2)^(2*i) ≤ (I.card.descFactorial (2*i) : ℝ) := by
    have h₀ : I.card ≤ (I.card + 1 - 2*i) + (I.card + 1 - 2*i) := by omega
    have h₁ : (I.card : ℝ) ≤ ((I.card+1-2*i : ℕ) : ℝ) + ((I.card+1-2*i : ℕ) : ℝ) := by
      exact_mod_cast h₀
    have h₂ : (I.card : ℝ)/2 ≤ ((I.card+1-2*i : ℕ) : ℝ) := by linarith only [h₁]
    exact (pow_le_pow_left₀ (by positivity) h₂ _).trans
      (by exact_mod_cast Nat.pow_sub_le_descFactorial I.card (2*i))
  have hP : 0 < (I.card.descFactorial (2*i) : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr (show 2*i ≤ I.card by omega)
  have hI' : 0 < (I.card : ℝ) := by exact_mod_cast hI
  calc
    _ ≤ (2:ℝ)^i * (k : ℝ)^i * (I.card : ℝ)^i / (I.card.descFactorial (2*i) : ℝ) :=
      div_le_div_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_left hK (by positivity)) hM (by positivity) (by positivity))
        hP.le
    _ ≤ (2:ℝ)^i * (k : ℝ)^i * (I.card : ℝ)^i / (((I.card : ℝ)/2)^(2*i)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hD
    _ = _ := by
      rw [← mul_pow,← mul_pow,pow_mul,← div_pow]
      congr 1
      field_simp
      <;> ring

end WindowSlices
