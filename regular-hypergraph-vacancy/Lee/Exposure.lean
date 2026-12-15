module

public import Lee.Mean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

@[expose] public section

namespace Lee
open Finset Real

/-- Cost for t remaining blocks with x alternative edges per t^k. -/
noncomputable def cost (k t : ℕ) (x : ℝ) :=
  ∑ i ∈ range t, log (1 + x * ((i : ℝ) + 1) ^ (k - 1))

variable {β : Type} {s : Finset β} {f : β → ℝ} {x : ℝ}

lemma log_average (hx : 0 < x) (hf : ∀ i ∈ s, 0 < f i)
    (h : ∑ i ∈ s, f i ≤ s.card * x) :
    ∑ i ∈ s, log (f i) ≤ s.card * log x := by
  have a := sum_le_sum (s := s) (f := fun i => log (f i) - log x)
    (g := fun i => f i * x⁻¹ - 1) fun i hi => by
      rw [← log_div (hf i hi).ne' hx.ne', ← div_eq_mul_inv]
      exact log_le_sub_one_of_pos (div_pos (hf i hi) hx)
  rw [sum_sub_distrib, sum_sub_distrib, ← sum_mul, sum_const, sum_const, nsmul_eq_mul,
    nsmul_eq_mul, mul_one, ← div_eq_mul_inv] at a
  exact sub_nonpos.mp (a.trans (sub_nonpos.mpr ((div_le_iff₀ hx).mpr h)))

lemma cost_average (k t : ℕ) (hx : 0 ≤ x) (hf : ∀ i ∈ s, 0 ≤ f i)
    (h : ∑ i ∈ s, f i ≤ s.card * x) :
    s.card * exp (-cost k t x) ≤ ∑ i ∈ s, exp (-cost k t (f i)) := by
  have a : ∑ i ∈ s, cost k t (f i) ≤ s.card * cost k t x := by
    unfold cost
    rw [sum_comm, mul_sum]
    apply sum_le_sum
    intro j _
    apply log_average (by positivity) (fun i hi => by have := hf i hi; positivity)
    rw [sum_add_distrib, ← sum_mul, sum_const, nsmul_eq_mul, mul_add, ← mul_assoc]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right h (by positivity))
  have b := sum_le_sum (s := s) (f := fun i => cost k t x - cost k t (f i) + 1)
    (g := fun i => exp (-cost k t (f i)) / exp (-cost k t x)) fun i _ => by
      rw [← exp_sub, neg_sub_neg]
      exact add_one_le_exp _
  simp only [sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one,
    div_eq_mul_inv, ← sum_mul] at b
  rw [← div_eq_mul_inv] at b
  exact (le_div_iff₀ (exp_pos _)).mp (le_trans (by linarith only [a]) b)

/-- Bernoulli's inequality converts the exact first moment after deleting a
uniform block to a bound for the normalized number of alternative edges. -/
lemma normalized_average {k t : ℕ} (ht : s.card = t + 1) {y : ℝ} (hy : 0 ≤ y)
    (h : ∑ i ∈ s, f i ≤ ((s.card : ℝ) - k) * y) :
    ∑ i ∈ s, f i / (t : ℝ)^k ≤ s.card * (y / (s.card : ℝ)^k) := by
  have hs : (1 : ℝ) ≤ s.card := by rw [ht]; simp
  have hs' : (0 : ℝ) < s.card := by linarith
  by_cases h₀ : t = 0
  · by_cases hk : k = 0
    · simpa [hk] using h
    · simp [h₀, zero_pow hk, ht, hy]
  have ht' : (0 : ℝ) < t := by exact_mod_cast Nat.pos_of_ne_zero h₀
  have hb := one_add_mul_le_pow (a := -1 / (s.card : ℝ))
    (by rw [le_div_iff₀ hs']; linarith) k
  rw [show 1 + -1 / (s.card : ℝ) = t / (s.card : ℝ) by
    field_simp; rw [ht]; push_cast; ring, div_pow] at hb
  have aux : (s.card : ℝ) - k ≤ s.card * ((t : ℝ)^k / (s.card : ℝ)^k) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hb hs'.le)
    field_simp
    linarith
  simp only [div_eq_mul_inv, ← sum_mul]
  rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  refine h.trans ((mul_le_mul_of_nonneg_right aux hy).trans ?_)
  exact le_of_eq (by ring)

end Lee
