module

public import FixedProof.Scores.MaxC

@[expose] public section

/-! Jensen's inequality for the inside deletion and the conditional
decomposition of a downward exchange into an addition and a deletion. -/

open Finset
open scoped BigOperators Classical

namespace Exchange
open Last.Sc

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
  [Nonempty I] [Nonempty J] [Nonempty K]

/-- Given the martingale extension of a deletion increment to a resampling
of the removed label, its average square is bounded by the resampling energy. -/
theorem deletion_jensen (d : I → ℝ) (swap : I → J → ℝ) {a : ℝ}
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (hs : ∀ i, d i = a * EE (swap i)) :
    EE (fun i => d i ^ 2) ≤ EE (fun i => EE (fun j => swap i j ^ 2)) := by
  have ap : a ^ 2 ≤ 1 := by nlinarith
  apply EE_mono
  intro i
  rw [hs, mul_pow]
  have pp : (EE (swap i)) ^ 2 ≤ EE (fun j => swap i j ^ 2) := by
    have h := expect_mul_sq_le_sq_mul_sq (univ : Finset J) (fun _ => (1 : ℝ)) (swap i)
    simpa only [EE, one_mul, one_pow, Fintype.expect_const] using h
  calc
    _ ≤ (EE (swap i)) ^ 2 := mul_le_of_le_one_left (sq_nonneg _) ap
    _ ≤ _ := pp

/-- Average the outside addition first. It contributes no drift, and its
square and the inside deletion square both contribute to the second moment. -/
theorem exchange_moments (addStep : K → ℝ) (deleteStep : K → I → ℝ)
    (hAdd : EE addStep = 0) :
    EE (fun y => EE (fun x => addStep y + deleteStep y x)) =
      EE (fun y => EE (deleteStep y)) ∧
    EE (fun y => EE (fun x => (addStep y + deleteStep y x) ^ 2)) ≤
      2 * (EE (fun y => addStep y ^ 2) + EE (fun y => EE (fun x => deleteStep y x ^ 2))) := by
  constructor
  · simp only [EE_add, EE_const, hAdd, zero_add]
  · calc
      _ ≤ EE (fun y => EE (fun x => 2 * (addStep y ^ 2 + deleteStep y x ^ 2))) := by
        refine EE_mono fun y => EE_mono fun x => ?_
        nlinarith [sq_nonneg (addStep y - deleteStep y x)]
      _ = _ := by
        simp only [EE_mul, EE_add, EE_const]

/-- Extend a row from which x has been deleted by one uniform label.
One completion restores x, and all other completions resample its label. -/
theorem deletion_identity {α : Type*} [DecidableEq α] (Q : Finset α) (x : α)
    (hx : x ∉ Q) (hQ : Q.Nonempty) (g : α → ℝ) :
    (𝔼 y ∈ insert x Q, g y) - g x =
      (Q.card : ℝ) / (Q.card + 1) * ((𝔼 y ∈ Q, g y) - g x) := by
  have hq : (0 : ℝ) < Q.card := by exact_mod_cast card_pos.2 hQ
  simp only [expect_eq_sum_div_card, sum_insert hx, card_insert_of_notMem hx, Nat.cast_add,
    Nat.cast_one]
  field_simp
  ring

end Exchange
