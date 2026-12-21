module

public import DebSokal.Foundation.FirstOrder
public import DebSokal.Recurrence.Triangular

/-!
# Translating a row polynomial

The binomial expansion gives the coefficient of degree `j` after translation by `x`. Its
slope in direction `z` is `z * (j + 1)` times the next coefficient. At zero the
translation recovers every lower triangular row.
-/

@[expose] public section

noncomputable section
namespace DebSokal.Translate
open Triangles Finset Peel

def move (A : Array2) (x : ℝ) : Array2 := fun n j =>
  ∑ l ∈ range (n+1), A n l * l.choose j * x^(l-j)

lemma move_zero {A : Array2} (ha : Lower A) : move A 0 = A := by
  funext n j
  rw [move,sum_eq_single j]
  · by_cases e : n < j
    · rw [ha.2 _ _ e]; simp
    simp
  · intro l _ ne
    rcases lt_or_gt_of_ne ne with lt|gt
    · simp [Nat.choose_eq_zero_of_lt lt]
    simp [zero_pow (Nat.sub_ne_zero_of_lt gt)]
  · intro h
    simp [ha.2 _ _ (show n < j by simp at h; omega)]

lemma row_slope (A : Array2) (x z : ℝ) (n j : ℕ) :
    Slope (fun h => move A (x+h*z) n j) (z*(j+1:ℝ)*move A x n (j+1)) := by
  simp only [move,mul_sum]
  apply Slope.sum (F:=fun l h => A n l * l.choose j * (x+h*z)^(l-j))
  intro l
  convert (Slope.power x z (l-j)).scale (A n l * l.choose j) using 1
  have a : (l.choose (j+1):ℝ) * (j+1:ℝ) = l.choose j * (↑(l-j:ℕ):ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq l j
  rw [← Nat.sub_sub]
  calc
    _ = A n l * z * x^(l-j-1) * ((l.choose (j+1):ℝ)*(j+1:ℝ)) := by ring
    _ = _ := by rw [a]; ring

end DebSokal.Translate
