module

public import Chord.Packing
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

namespace Chord.Packing

def evalReal (x : ℝ) : List ℝ → ℝ
  | [] => 0
  | a :: as => a + x * evalReal x as

private theorem evalReal_nonneg {x : ℝ} (hx : 0 ≤ x) (as : List ℝ)
    (h : ∀ a ∈ as, 0 ≤ a) : 0 ≤ evalReal x as := by
  induction as with
  | nil => exact le_rfl
  | cons a as ih =>
    exact add_nonneg (h a (by simp))
      (mul_nonneg hx (ih fun b hb => h b (List.mem_cons_of_mem _ hb)))

/-- Evaluate integer coefficient rows at real coordinates.
The inner Horner evaluations use the first coordinate. -/
def polyReal (x y : ℝ) (rows : List (List ℤ)) : ℝ :=
  evalReal y (rows.map fun row => evalReal x (row.map (fun a : ℤ => (a : ℝ))))

theorem polyReal_nonneg_of_coefficients {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    {rows : List (List ℤ)} (coeffs : ∀ r ∈ rows, ∀ a ∈ r, 0 ≤ a) :
    0 ≤ polyReal x y rows := by
  apply evalReal_nonneg hy
  intro v hv
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hv
  apply evalReal_nonneg hx
  intro a ha
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp ha
  exact_mod_cast coeffs r hr z hz

end Chord.Packing
