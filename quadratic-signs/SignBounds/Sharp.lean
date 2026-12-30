module
public import SignBounds.Defs
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

@[expose] public noncomputable section
namespace QuadraticSigns
variable {n : ℕ}

def ones : Mat 4 := fun _ _ => 1

theorem cube_sum (f : Cube (n+1) → ℝ) :
    ∑ x, f x = (∑ x : Cube n, f (Fin.cons true x)) +
      ∑ x : Cube n, f (Fin.cons false x) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Bool)) f,
    Fintype.sum_prod_type, Fintype.sum_bool]
  rfl

theorem ones_value (x : Cube 4) :
    centered ones x = (∑ i, sign (x i)) ^ 2 - 4 := by
  simp [centered, form, ones, Matrix.trace, Matrix.diag, sq, Finset.sum_mul,
    Finset.mul_sum]
  exact Finset.sum_comm

theorem ones_prob : prob (fun x => centered ones x > 0) = 1/8 := by
  unfold prob
  simp only [ones_value, cube_sum, Fintype.sum_unique, Fin.sum_univ_succ,
    Fin.cons_zero, Fin.cons_succ]
  norm_num [sign, Cube]

theorem neg_centered (B : Mat n) (x : Cube n) :
    centered (-B) x = -centered B x := by
  simp [centered, form, sub_eq_add_neg, add_comm]

theorem sharpCore :
    ∃ B : Mat 4, (∀ i j, B i j = B j i) ∧ (∃ x, centered B x ≠ 0) ∧
      prob (fun x => centered B x > 0) = 1/8 ∧
      prob (fun x => centered (-B) x < 0) = 1/8 := by
  refine ⟨ones, fun _ _ => rfl, ⟨fun _ => true, ?_⟩, ones_prob, ?_⟩
  · norm_num [ones_value, sign]
  · simp only [neg_centered, neg_lt_zero]
    exact ones_prob
end QuadraticSigns
