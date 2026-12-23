module

public import SavEight.CycleWalks
public import SavEight.Sums8
public import SavEight.TripleSum

@[expose] public section

/-!
# The number of 8-cycles of a regular tournament

The exact formula for `2048 c₈` in terms of the sign matrix.
-/

namespace SavchenkoEight
open Finset Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

set_option linter.unusedSectionVars false

theorem sum_rot (f : (Fin 8 → V) → ℚ) : ∑ x, ∑ k, f (rot k x) = 8 * ∑ x, f x := by
  rw [sum_comm]
  have : ∀ k : Fin 8, ∑ x, f (rot k x) = ∑ x, f x := fun k =>
    ((Equiv.addRight k).symm.arrowCongr (Equiv.refl V)).sum_comp f
  simp only [this, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num

theorem sum_injective {B : Matrix V V ℚ} (hB : IsAdj B) :
    ∑ x, (if Function.Injective x then walk B x else 0) =
    ∑ x, walk B x - 8 * ∑ x, t_a B x - 4 * ∑ x, t_b B x
      + 8 * ∑ x, t_c B x + 8 * ∑ x, t_d B x + 8 * ∑ x, t_e B x + 8 * ∑ x, t_f B x
      + 4 * ∑ x, t_g B x + 2 * ∑ x, t_h B x
      - 8 * ∑ x, t_i B x - 8 * ∑ x, t_j B x - 8 * ∑ x, t_k B x
      - 4 * ∑ x, t_l B x + ∑ x, t_m B x := by
  simp only [inclusion_exclusion hB, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_rot]
  ring

namespace IsSign
variable {A : Matrix V V ℚ} (h : IsSign A)
include h

theorem isAdj : IsAdj (bOf A) := by
  refine ⟨fun i j => ?_, fun i => ?_, fun i j => ?_⟩
  · rw [h.B_entry]
    by_cases e : i = j
    · subst e; left; simp [h.diag]
    · have := h.sq i j e
      rcases mul_self_eq_one_iff.mp this with e1 | e1
      · right; rw [ite_eq_right e, e1]; norm_num
      · left; rw [ite_eq_right e, e1]; norm_num
  · rw [h.B_entry]; simp [h.diag]
  · rw [h.B_entry, h.B_entry, h.skew i j]
    by_cases e : i = j
    · subst e; simp [h.diag]
    · rw [ite_eq_right e, ite_eq_right (Ne.symm e)]; linear_combination (-1 / 4) * h.sq i j e

theorem B_sq (a b : V) : bOf A a b * bOf A a b = bOf A a b := by
  rcases h.isAdj.bit a b with e | e <;> rw [e] <;> norm_num

theorem eval_a : ∑ v, (bOf A * bOf A * bOf A) v v * (bOf A * bOf A * (bOf A * bOf A) * bOf A) v v =
    (ord V ^ 2 - 1) / 8 * ((((ord V - 1) * (ord V - 2) * (ord V ^ 2 - 2 * ord V + 2)
      + 10 * (ord V - 1)) * ord V - 5 * S4 A) / 32) := by
  have e : ∀ v, (bOf A * bOf A * bOf A) v v * (bOf A * bOf A * (bOf A * bOf A) * bOf A) v v =
      (ord V ^ 2 - 1) / 8 * (((ord V - 1) * (ord V - 2) * (ord V ^ 2 - 2 * ord V + 2)
      + 10 * (ord V - 1)) / 32) - (ord V ^ 2 - 1) / 8 * (5 / 32) * mL A v v := by
    intro v
    rw [h.Q_entry, h.U_diag, h.N_diag, h.M_diag, h.diag]; simp only [ite_true]; ring
  simp only [e, sum_sub_distrib, ← mul_sum, h.sum_L_diag, sum_const, card_univ, nsmul_eq_mul]
  simp only [ord]; ring

theorem eval_b : ∑ v, (bOf A * bOf A * (bOf A * bOf A)) v v * (bOf A * bOf A * (bOf A * bOf A)) v v =
    (((ord V - 2) * (ord V ^ 2 - 2 * ord V + 2) - 6 * (ord V - 1) + 1) ^ 2 * ord V
      + 2 * ((ord V - 2) * (ord V ^ 2 - 2 * ord V + 2) - 6 * (ord V - 1) + 1) * S4 A + Y A) / 256 := by
  have e : ∀ v, (bOf A * bOf A * (bOf A * bOf A)) v v * (bOf A * bOf A * (bOf A * bOf A)) v v =
      ((ord V - 2) * (ord V ^ 2 - 2 * ord V + 2) - 6 * (ord V - 1) + 1) ^ 2 / 256
      + 2 * ((ord V - 2) * (ord V ^ 2 - 2 * ord V + 2) - 6 * (ord V - 1) + 1) / 256 * mL A v v
      + 1 / 256 * mL A v v ^ 2 := by
    intro v
    rw [h.R_entry, h.N_diag, h.M_diag, h.diag]; simp only [ite_true]; ring
  simp only [e, sum_add_distrib, ← mul_sum, h.sum_L_diag, sum_const, card_univ, nsmul_eq_mul]
  simp only [ord, Y]; ring

/-- The exact count of closed injective sequences of length 8. -/
theorem injective_walks : 256 * ∑ x : Fin 8 → V, (if Function.Injective x then walk (bOf A) x else 0) =
    ord V ^ 8 - 20 * ord V ^ 7 + 150 * ord V ^ 6 - 544 * ord V ^ 5 + 894 * ord V ^ 4
      - 544 * ord V ^ 3 + 63 * ord V
      + (-8 * ord V ^ 3 + 132 * ord V ^ 2 - 520 * ord V + 894) * S4 A
      + (208 - 16 * ord V) * Th A + (104 - 8 * ord V) * K3 A
      - 36 * S6 A + 8 * X A + 2 * K4 A - 4 * Y A + S8 A := by
  have p := Powers.mk' h.B_sq
  rw [sum_injective h.isAdj, sum_t8 p, sum_a p, sum_b p, sum_c p, sum_d p, sum_e p, sum_f p,
    sum_g p, sum_h p, sum_i p, sum_j p, sum_k p, sum_l p, sum_m p]
  rw [h.eval_t8, h.eval_a, h.eval_b, h.eval_c, h.eval_d, h.eval_e, h.eval_f, h.eval_g, h.eval_h,
    h.eval_i, h.eval_j, h.eval_k, h.eval_l, h.eval_m]
  ring

end IsSign
end SavchenkoEight
