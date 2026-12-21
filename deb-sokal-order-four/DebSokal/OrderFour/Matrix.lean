module

public import DebSokal.OrderFour.Determinants

/-!
# Finite matrix determinants and coefficient vectors

Relate the explicit three- and four-row determinant formulas to the determinants of
matrices selected by finite indices. This lets the local sign statements apply to the
original matrix minors.
-/

@[expose] public section

noncomputable section
namespace DebSokal.Four
open Three (Vec)

lemma matrix_three (g h t : Vec) (c : Fin 4 → ℕ) (p : Fin 4) :
    (Matrix.of fun i j : Fin 3 => (![g,h,t] i) (c (p.succAbove j))).det =
    Three.det g h t (c (p.succAbove 0)) (c (p.succAbove 1)) (c (p.succAbove 2)) := by
  rw [Matrix.det_fin_three]
  change g _ * h _ * t _ - g _ * h _ * t _ - g _ * h _ * t _ + g _ * h _ * t _ +
    g _ * h _ * t _ - g _ * h _ * t _ = _
  unfold Three.det
  ring

lemma matrix_four (f g h t : Three.Vec) (c : Fin 4 → ℕ) :
    (Matrix.of (fun i j : Fin 4 => (![f,g,h,t] i) (c j))).det =
    det f g h t (c 0) (c 1) (c 2) (c 3) := by
  rw [Matrix.det_succ_row_zero]
  have d (p : Fin 4) :
      ((Matrix.of fun i j : Fin 4 => (![f,g,h,t] i) (c j)).submatrix Fin.succ p.succAbove).det =
      Three.det g h t (c (p.succAbove 0)) (c (p.succAbove 1)) (c (p.succAbove 2)) :=
    matrix_three g h t c p
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero,d,
    Fin.val_zero,Fin.val_succ,Matrix.of_apply,Matrix.cons_val_zero]
  change (-1:ℝ)^0*f (c 0)*Three.det g h t (c 1) (c 2) (c 3) +
    ((-1:ℝ)^1*f (c 1)*Three.det g h t (c 0) (c 2) (c 3) +
    ((-1:ℝ)^2*f (c 2)*Three.det g h t (c 0) (c 1) (c 3) +
    (-1:ℝ)^3*f (c 3)*Three.det g h t (c 0) (c 1) (c 2))) = _
  unfold det
  ring
end DebSokal.Four
