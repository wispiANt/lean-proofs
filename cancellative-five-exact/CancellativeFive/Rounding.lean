module

public import CancellativeFive.Foundation
public import CancellativeFive.Weighted
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace CancellativeFive.Weighted
open Finset

set_option maxHeartbeats 800000 in
/-- Clear both denominators and write n = 5k + 15 + j. All nonzero
coefficients of each difference are positive in the new variable k. -/
theorem rounding_differences {n : ℕ} (hn : 15 ≤ n) :
    0 < 20 * 3125 * (P n : ℝ) - 19 * (n : ℝ)^5 ∧
    0 < 3125 * (P n : ℝ) - (n : ℝ)^5 + (n : ℝ)^4 := by
  let k := n / 5 - 3
  have h : n = 5*k+15 ∨ n = 5*k+16 ∨ n = 5*k+17 ∨ n = 5*k+18 ∨ n = 5*k+19 := by
    omega
  have e : P n = (n/5) * ((n+1)/5) * ((n+2)/5) * ((n+3)/5) * ((n+4)/5) := by
    simp [P, prod_range_succ]
  rw [e]
  have h0 : n/5 = k+3 := by omega
  rw [h0]
  rcases h with h|h|h|h|h
  all_goals
    first | rw [show (n+1)/5 = k+3 by omega] | rw [show (n+1)/5 = k+4 by omega]
    first | rw [show (n+2)/5 = k+3 by omega] | rw [show (n+2)/5 = k+4 by omega]
    first | rw [show (n+3)/5 = k+3 by omega] | rw [show (n+3)/5 = k+4 by omega]
    first | rw [show (n+4)/5 = k+3 by omega] | rw [show (n+4)/5 = k+4 by omega]
    rw [h]
    push_cast
    constructor <;> ring_nf <;> positivity

theorem rounding_ratios {n : ℕ} (hn : 15 ≤ n) :
    19/20 < 3125 * (P n : ℝ) / (n : ℝ)^5 ∧
    1 - 1/(n : ℝ) < 3125 * (P n : ℝ) / (n : ℝ)^5 := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨h₁,h₂⟩ := rounding_differences hn
  constructor
  · field_simp
    linarith only [h₁]
  · field_simp
    linarith only [h₂]

/-- Concentration on one edge implies strictness for positive integer weights.
The vertex outside the edge contributes at least one unit before rescaling. -/
theorem strict_integer_of_concentration {V : Type*} [Fintype V] [DecidableEq V]
    {H : Finset (Finset V)} (h5 : ∀ E ∈ H, E.card = 5) (ht : 6 ≤ Fintype.card V)
    (hcon : ∀ x ∈ Simplex V, 19/20 ≤ 3125 * poly H x →
      ∃ E ∈ H, (∑ i ∈ univ \ E, x i) ≤ 1 - 3125 * poly H x)
    {n : ℕ} (hn : 15 ≤ n) (a : V → ℕ) (ha : ∀ i, 0 < a i) (hs : ∑ i, a i = n) :
    (∑ E ∈ H, ∏ i ∈ E, a i) < P n := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  let x : V → ℝ := fun i => (a i : ℝ) / n
  have hx : x ∈ Simplex V := by
    constructor
    · intro i
      exact div_nonneg (Nat.cast_nonneg _) hn'.le
    · simp only [x, div_eq_mul_inv, ← sum_mul, ← Nat.cast_sum, hs, mul_inv_cancel₀ hn'.ne']
  obtain ⟨r₁,r₂⟩ := rounding_ratios hn
  have strict : 3125 * poly H x < 3125 * (P n : ℝ) / (n : ℝ)^5 := by
    rcases lt_or_ge (3125 * poly H x) (19/20) with h|h
    · exact h.trans r₁
    obtain ⟨E,hE,hout⟩ := hcon x hx h
    have hlt : E.card < (univ : Finset V).card := by
      rw [h5 E hE, card_univ]
      omega
    obtain ⟨i,hi,hiE⟩ := exists_mem_notMem_of_card_lt_card hlt
    have hi' : 1/(n : ℝ) ≤ x i :=
      div_le_div_of_nonneg_right (by exact_mod_cast (show 1 ≤ a i from ha i)) hn'.le
    have hmass := hi'.trans (single_le_sum (f := x) (fun j _ => hx.1 j)
      (mem_sdiff.mpr ⟨hi,hiE⟩))
    exact lt_of_le_of_lt (by linarith only [hmass,hout]) r₂
  have hom : poly H x = ((∑ E ∈ H, ∏ i ∈ E, a i : ℕ) : ℝ) / (n : ℝ)^5 := by
    rw [poly, Nat.cast_sum, div_eq_mul_inv, sum_mul]
    apply sum_congr rfl
    intro E hE
    simp only [x, prod_div_distrib, prod_const, h5 E hE, Nat.cast_prod]
    rw [div_eq_mul_inv]
  rw [hom, ← mul_div_assoc] at strict
  have less := (div_lt_div_iff_of_pos_right (pow_pos hn' 5)).mp strict
  exact_mod_cast (lt_of_mul_lt_mul_left less (by norm_num : (0:ℝ) ≤ 3125))

end CancellativeFive.Weighted
