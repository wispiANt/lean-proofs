module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic

@[expose] public section

/-! # Averages over all placements: one row and two rows -/

open Finset

namespace Packets

variable {r : ℕ}

/-- one row of a uniform placement -/
lemma sum_perm_one [NeZero r] (i : Fin r) (f : Fin r → ℝ) :
    ∑ π : Equiv.Perm (Fin r), f (π i) = (r.factorial : ℝ) / r * ∑ j, f j := by
  have h1 : ∀ k, ∑ π : Equiv.Perm (Fin r), f (π k) = ∑ π : Equiv.Perm (Fin r), f (π i) := fun k =>
    Fintype.sum_equiv (Equiv.mulRight (Equiv.swap i k)) _ _ fun π => by simp
  have h2 : ∑ k, ∑ π : Equiv.Perm (Fin r), f (π k) = r.factorial * ∑ j, f j := by
    rw [sum_comm]
    simp only [Equiv.sum_comp]
    simp [Fintype.card_perm]
  simp only [h1, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
  have : (r : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne r
  field_simp
  linarith

/-- two rows of a uniform placement -/
lemma sum_perm_two (hr : 2 ≤ r) {i k : Fin r} (hik : i ≠ k) (f : Fin r → Fin r → ℝ) :
    ∑ π : Equiv.Perm (Fin r), f (π i) (π k) =
      (r.factorial : ℝ) / (r * (r - 1)) * (∑ j, ∑ l, f j l - ∑ j, f j j) := by
  have hr0 : (r : ℝ) ≠ 0 := by have : r ≠ 0 := by omega
                               exact_mod_cast this
  have hr1 : (r : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  -- all ordered pairs of different rows give the same sum
  have h1 : ∀ a b : Fin r, a ≠ b → ∑ π : Equiv.Perm (Fin r), f (π a) (π b) =
      ∑ π : Equiv.Perm (Fin r), f (π i) (π k) := by
    intro a b hab
    obtain ⟨σ, h1, h2⟩ : ∃ σ : Equiv.Perm (Fin r), σ i = a ∧ σ k = b := by
      refine ⟨Equiv.swap (Equiv.swap i a k) b * Equiv.swap i a, ?_, ?_⟩
      · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
        refine Equiv.swap_apply_of_ne_of_ne (fun h => hik ?_) hab
        have := congrArg (Equiv.swap i a) h
        rw [Equiv.swap_apply_right, Equiv.swap_apply_self] at this
        exact this
      · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
    refine Fintype.sum_equiv (Equiv.mulRight σ) _ _ fun π => ?_
    simp [h1, h2]
  have h2 : ∑ a, ∑ b, ∑ π : Equiv.Perm (Fin r), f (π a) (π b) = r.factorial * ∑ j, ∑ l, f j l := by
    have : ∀ a, ∑ b, ∑ π : Equiv.Perm (Fin r), f (π a) (π b) =
        ∑ π : Equiv.Perm (Fin r), ∑ l, f (π a) l := fun a => by
      rw [sum_comm]; exact sum_congr rfl fun π _ => Equiv.sum_comp π (f (π a))
    simp only [this]
    rw [sum_comm]
    have : ∀ π : Equiv.Perm (Fin r), ∑ a, ∑ l, f (π a) l = ∑ j, ∑ l, f j l := fun π =>
      Equiv.sum_comp π fun j => ∑ l, f j l
    simp [this, Fintype.card_perm]
  have h3 : ∑ a, ∑ π : Equiv.Perm (Fin r), f (π a) (π a) = r.factorial * ∑ j, f j j := by
    rw [sum_comm]
    have : ∀ π : Equiv.Perm (Fin r), ∑ a, f (π a) (π a) = ∑ j, f j j := fun π =>
      Equiv.sum_comp π fun j => f j j
    simp [this, Fintype.card_perm]
  have h4 : ∀ a, ∑ b, ∑ π : Equiv.Perm (Fin r), f (π a) (π b) =
      ∑ π : Equiv.Perm (Fin r), f (π a) (π a) + ((r : ℝ) - 1) * ∑ π : Equiv.Perm (Fin r), f (π i) (π k) := by
    intro a
    rw [← add_sum_erase _ _ (mem_univ a)]
    congr 1
    rw [sum_congr rfl fun b hb => h1 a b (ne_of_mem_erase hb).symm, sum_const, card_erase_of_mem (mem_univ a),
      card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega)]
    simp
  simp only [h4, sum_add_distrib, h3, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
  field_simp
  linarith

end Packets
