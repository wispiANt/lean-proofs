module
public import AsymmetricCovering.Lower
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section
namespace AsymmetricCovering
open Finset

theorem weight_variance {I : Type} [DecidableEq I] (s : Finset I) :
    ∑ x ∈ s.powerset, (2 * (x.card : ℝ) - s.card)^2 = s.card * (2 : ℝ)^s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_powerset_insert hi, ← sum_add_distrib, card_insert_of_notMem hi]
    calc
      _ = ∑ x ∈ s.powerset, (2 * (2 * (x.card : ℝ) - s.card)^2 + 2) := by
        apply sum_congr rfl
        intro x hx
        rw [card_insert_of_notMem (show i ∉ x from fun h => hi (mem_powerset.mp hx h))]
        push_cast
        ring
      _ = _ := by
        rw [sum_add_distrib, ← mul_sum, ih, sum_const, nsmul_eq_mul, card_powerset, pow_succ]
        push_cast
        ring

/-- Finite lower bound with an arbitrary cutoff and a squared tail penalty. -/
theorem lower_with_tail (n R w : ℕ) (b : ℝ) (hb : 0 ≤ b)
    (hw : (n : ℝ) + b ≤ 2 * w) :
    (2 : ℝ)^n * b^2 ≤
      (D n R : ℝ) * (∑ j ∈ range (R+1), ((w+R).choose j : ℝ)) * b^2 + n * (2 : ℝ)^n := by
  let G := univ.filter (fun x : Word n => x.card ≤ w)
  have h : ∀ x : Word n, b^2 ≤ (if x ∈ G then b^2 else 0) + (2 * (x.card : ℝ) - n)^2 := by
    intro x
    split
    · exact le_add_of_nonneg_right (sq_nonneg _)
    · rename_i hx
      have hl : w < x.card := by simpa [G] using hx
      have hl' : (w : ℝ) < x.card := by exact_mod_cast hl
      rw [zero_add]
      exact pow_le_pow_left₀ hb (by linarith) _
  have hall := sum_le_sum (s := univ) (fun x _ => h x)
  have hv := weight_variance (univ : Finset (Fin n))
  rw [powerset_univ, card_univ, Fintype.card_fin] at hv
  rw [sum_const, nsmul_eq_mul, sum_add_distrib, hv, ← sum_filter, sum_const,
    nsmul_eq_mul] at hall
  have he : (univ.filter (fun x : Word n => x ∈ G)) = G := by ext; simp
  rw [he,card_univ] at hall
  have hc : Fintype.card (Word n) = 2^n := by simp [Word]
  rw [hc] at hall
  push_cast at hall
  apply hall.trans
  gcongr
  have bound := Nat.cast_le (α := ℝ) |>.mpr (truncated_sphere_bound n R w)
  push_cast at bound
  exact bound

end AsymmetricCovering
