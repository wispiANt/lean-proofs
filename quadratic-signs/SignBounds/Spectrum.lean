module
import Mathlib.Tactic.LinearCombination
public import SignBounds.Matrix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace QuadraticSigns
open Finset
variable {n : ℕ}
def bits (s : Cube n) := univ.filter (fun i => s i = true)
def anti (x : Cube n) : Cube n := fun i => !(x i)
def blank : Cube n := fun _ => false

theorem char_prod (s x : Cube n) : χ s x = ∏ i ∈ bits s, sign (x i) := by
  simp [χ, bits, prod_filter]

theorem char_symm (s x : Cube n) : χ s x = χ x s * (-1:ℝ)^((bits s).card) *
    (-1:ℝ)^((bits x).card) := by
  have h (s : Cube n) : (-1:ℝ)^((bits s).card) = ∏ i, if s i then (-1:ℝ) else 1 := by
    rw [← prod_filter, prod_const]; rfl
  rw [h, h]
  unfold χ
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  cases s i <;> cases x i <;> norm_num [sign]

theorem anti_char (s x : Cube n) :
    χ s (anti x) = (-1:ℝ)^(bits s).card * χ s x := by
  have h (i) : sign (anti x i) = -1 * sign (x i) := by
    unfold anti
    cases x i <;> norm_num [sign]
  simp_rw [char_prod, h, prod_mul_distrib, prod_const]

theorem even_coeff (f : Cube n → ℝ) (hf : ∀ x, f (anti x) = f x) (s : Cube n)
    (hs : (bits s).card = 1 ∨ (bits s).card = 3) : coeff f s = 0 := by
  have h : ∑ x, f x * χ s x = ∑ x, -(f x * χ s x) := by
    have ha : Function.Involutive (@anti n) := by intro x; funext i; simp [anti]
    apply Fintype.sum_equiv (Equiv.mk anti anti ha ha)
    intro x
    change _ = -(f (anti x) * χ s (anti x))
    rw [hf, anti_char]
    rcases hs with h|h <;> norm_num [h]
  rw [sum_neg_distrib] at h
  unfold coeff
  rw [show ∑ x, f x * χ s x = 0 by linarith, zero_div]

def lowPart (h : Cube n → ℝ) (x : Cube n) :=
  ∑ s, if (bits s).card = 2 then coeff h s * χ s x else 0

theorem char_orth (s t : Cube n) :
    ∑ x, χ s x * χ t x = if s = t then (Fintype.card (Cube n) : ℝ) else 0 := by
  by_cases he : s = t
  · subst t
    have h (x : Cube n) : χ s x * χ s x = 1 := by
      rw [char_prod, ← prod_mul_distrib]
      apply prod_eq_one
      intro i _
      cases x i <;> norm_num [sign]
    simp [h]
  · have h (x : Cube n) : χ s x * χ t x =
        (χ x s * χ x t) * ((-1:ℝ)^(bits s).card * (-1:ℝ)^(bits t).card) := by
      have hsq : ((-1:ℝ)^(bits x).card)^2 = 1 := by
        rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
      rw [char_symm s x, char_symm t x]
      linear_combination (χ x s * χ x t * (-1:ℝ)^(bits s).card * (-1:ℝ)^(bits t).card) * hsq
    simp_rw [h, ← sum_mul, orth, ite_eq_right he, zero_mul]

theorem low_coeff (h : Cube n → ℝ) (s : Cube n) :
    coeff (lowPart h) s = if (bits s).card = 2 then coeff h s else 0 := by
  unfold coeff lowPart
  simp_rw [sum_mul, ite_mul, zero_mul, mul_assoc]
  rw [sum_comm]
  simp_rw [sum_ite_irrel, sum_const_zero, ← mul_sum, char_orth]
  rw [sum_eq_single s]
  · split <;> simp_all [coeff]
  · intro t _ ht; simp [ht]
  · simp

theorem low_dot (h g : Cube n → ℝ) :
    (∑ x, lowPart h x * g x) / Fintype.card (Cube n) =
      ∑ s, if (bits s).card = 2 then coeff h s * coeff g s else 0 := by
  unfold lowPart
  simp_rw [sum_mul, ite_mul, zero_mul, mul_assoc, mul_comm (χ _ _) (g _)]
  rw [sum_comm]
  simp_rw [sum_ite_irrel, sum_const_zero, ← mul_sum]
  simp only [coeff, div_eq_mul_inv, sum_mul, ite_mul, zero_mul, mul_assoc]

theorem low_self (h : Cube n → ℝ) :
    ∑ x, lowPart h x * h x = ∑ x, lowPart h x ^ 2 := by
  apply (div_left_inj₀ (show (Fintype.card (Cube n) : ℝ) ≠ 0 by positivity)).mp
  simp_rw [sq, low_dot, low_coeff]
  apply sum_congr rfl
  intro i _
  split <;> simp_all

theorem low_energy (f : Cube n → ℝ) :
    ∑ i, (∑ x, lowPart (diff i f) x ^ 2) / Fintype.card (Cube n) =
      ∑ s, if (bits s).card = 2 then 2 * coeff f s ^ 2 else 0 := by
  simp_rw [← parseval, low_coeff, diff_coeff]
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  by_cases h : (bits s).card = 2
  · simp only [h, ↓reduceIte, ite_pow, zero_pow (by decide : 2 ≠ 0), ← sum_filter,
      sum_const, nsmul_eq_mul]
    change ((bits s).card : ℝ) * _ = _
    rw [h]; norm_num
  · simp [h]


theorem spectral_gap (f : Cube n → ℝ) (hf : ∀ x, f (anti x) = f x) :
    4 * ((∑ x, f x ^ 2) / Fintype.card (Cube n) -
      ((∑ x, f x) / Fintype.card (Cube n))^2) ≤
    (∑ i, (∑ x, diff i f x ^ 2) / Fintype.card (Cube n)) +
      ∑ i, (∑ x, lowPart (diff i f) x ^ 2) / Fintype.card (Cube n) := by
  have hc : ((∑ x, f x) / Fintype.card (Cube n))^2 =
      ∑ s : Cube n, if s = blank then coeff f s ^ 2 else 0 := by
    simp [coeff, blank, χ]
  rw [hc, ← parseval, ← sum_sub_distrib, mul_sum, flip_energy, low_energy, ← sum_add_distrib]
  apply sum_le_sum
  intro s _
  rw [sum_boole]
  change _ ≤ ((bits s).card : ℝ) * _ + _
  by_cases h0 : s = blank
  · subst s; simp [blank, bits]
  have hn : (bits s).card ≠ 0 := by
    intro h
    apply h0
    funext i
    have := show i ∉ bits s by rw [card_eq_zero.mp h]; simp
    simpa [bits, blank] using this
  rw [ite_eq_right h0]
  by_cases h : (bits s).card = 1 ∨ (bits s).card = 3
  · simp [even_coeff f hf s h]
  by_cases h2 : (bits s).card = 2
  · simp [h2]; linarith
  · have hl : (4:ℝ) ≤ (bits s).card := by
      exact_mod_cast (show 4 ≤ (bits s).card by omega)
    simpa [h2] using mul_le_mul_of_nonneg_right hl (sq_nonneg (coeff f s))

end QuadraticSigns
