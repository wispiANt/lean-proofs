module

public import SavEight.Bridge
public import SavEight.Sums7
public import SavEight.PairSums7

@[expose] public section

/-!
# The number of 7-cycles of a regular tournament
-/

namespace SavchenkoEight
open Finset Matrix

section
variable {V : Type*} [Fintype V] [DecidableEq V]

set_option linter.unusedSectionVars false

theorem sum_rot7 (f : (Fin 7 → V) → ℚ) : ∑ x, ∑ k, f (rot7 k x) = 7 * ∑ x, f x := by
  rw [sum_comm]
  have : ∀ k : Fin 7, ∑ x, f (rot7 k x) = ∑ x, f x := fun k =>
    ((Equiv.addRight k).symm.arrowCongr (Equiv.refl V)).sum_comp f
  simp only [this, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num

theorem sum_injective7 {B : Matrix V V ℚ} (hB : IsAdj B) :
    ∑ x, (if Function.Injective x then walk7 B x else 0) =
    ∑ x, walk7 B x - 7 * ∑ x, t7_a B x + 7 * ∑ x, t7_c B x + 7 * ∑ x, t7_d B x
      - 7 * ∑ x, t7_i B x := by
  simp only [inclusion_exclusion7 hB, sum_add_distrib, sum_sub_distrib, sum_rot7]

namespace IsSign
variable {A : Matrix V V ℚ} (h : IsSign A)
include h

theorem eval_a7 : ∑ v, (bOf A * bOf A * bOf A) v v * (bOf A * bOf A * (bOf A * bOf A)) v v =
    (ord V ^ 2 - 1) / 8 * ((((ord V - 2) * (ord V ^ 2 - 2 * ord V + 2)
      - 6 * (ord V - 1) + 1) * ord V + S4 A) / 16) := by
  have e : ∀ v, (bOf A * bOf A * bOf A) v v * (bOf A * bOf A * (bOf A * bOf A)) v v =
      (ord V ^ 2 - 1) / 8 * (((ord V - 2) * (ord V ^ 2 - 2 * ord V + 2)
      - 6 * (ord V - 1) + 1) / 16) + (ord V ^ 2 - 1) / 8 / 16 * mL A v v := by
    intro v
    rw [h.Q_entry, h.R_entry, h.N_diag, h.M_diag, h.diag]; simp only [ite_true]; ring
  simp only [e, sum_add_distrib, ← mul_sum, h.sum_L_diag, sum_const, card_univ, nsmul_eq_mul]
  simp only [ord]; ring

theorem injective_walks7 :
    128 * ∑ x : Fin 7 → V, (if Function.Injective x then walk7 (bOf A) x else 0) =
    ord V ^ 7 - 14 * ord V ^ 6 + 70 * ord V ^ 5 - 126 * ord V ^ 4 + 84 * ord V ^ 3 - 15 * ord V
      - 7 * (ord V ^ 2 - 5 * ord V + 18) * S4 A - 14 * Th A - 7 * K3 A + 7 * S6 A := by
  have p := Powers.mk' h.B_sq
  rw [sum_injective7 h.isAdj, sum7_t p, sum7_a p, sum7_c p, sum7_d p, sum7_i p,
    h.eval_t7, h.eval_a7, h.eval_c7, h.eval_d7, h.eval_i7]
  ring

end IsSign
end

open scoped Classical
variable {V : Type*} [Fintype V]

theorem count_walks7 (T : Tournament V) : 7 * (T.cycleCount 7 : ℚ) =
    ∑ x : Fin 7 → V, if Function.Injective x then walk7 (bOf (sgn T)) x else 0 := by
  have h := cycleCount_mul T 6 (by norm_num)
  have h' : ((7 * T.cycleCount 7 : ℕ) : ℚ) = Nat.card (ClosedSeq T 6) := by exact_mod_cast h
  push_cast at h'
  rw [h', ClosedSeq, Nat.card_eq_fintype_card, Fintype.card_subtype, ← Finset.sum_boole]
  refine sum_congr rfl fun x _ => ?_
  simp only [walk7, arc_ind, Finset.prod_ite_zero, Finset.prod_const_one, mem_univ, true_implies]
  by_cases h1 : Function.Injective x <;> simp [h1]

/-- **The number of 7-cycles of a regular tournament.** -/
theorem seven_cycles (T : Tournament V) (hT : T.Regular) : 896 * (T.cycleCount 7 : ℚ) =
    ord V ^ 7 - 14 * ord V ^ 6 + 70 * ord V ^ 5 - 126 * ord V ^ 4 + 84 * ord V ^ 3 - 15 * ord V
      - 7 * (ord V ^ 2 - 5 * ord V + 18) * S4 (sgn T) - 14 * Th (sgn T) - 7 * K3 (sgn T)
      + 7 * S6 (sgn T) := by
  rw [← ((isSign_iff T).mp hT).injective_walks7, ← count_walks7]; ring

end SavchenkoEight
