module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

public section

theorem chooseParameter {D n : ℕ} (hd : 1 ≤ D) (hdn : D ≤ n) :
    ∃ t : ℕ, 1 ≤ t ∧ t ≤ n ∧ ∀ H : ℕ, t*D ≤ (t+1)*H + 2*t^2 + t →
      (D : ℝ) + 1 - Real.sqrt (8*(D+1 : ℝ)) ≤ H := by
  let s := Real.sqrt (((D : ℝ)+1)/2)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s^2 = ((D : ℝ)+1)/2 := Real.sq_sqrt (by positivity)
  have hd' : (1 : ℝ) ≤ D := by exact_mod_cast hd
  have hn' : (D : ℝ) ≤ n := by exact_mod_cast hdn
  have hs1 : 1 ≤ s := by nlinarith
  have hsn : s ≤ n := by nlinarith
  let t := ⌊s⌋₊
  refine ⟨t, Nat.le_floor (by simpa using hs1), Nat.floor_le_of_le hsn, ?_⟩
  intro H h
  have he : Real.sqrt (8*(D+1 : ℝ)) = 4*s := by
    rw [show 8*(D+1 : ℝ) = (4*s)^2 by nlinarith, Real.sqrt_sq (by positivity)]
  rw [he]
  have h' : (t : ℝ)*D ≤ (t+1 : ℝ)*H + 2*(t : ℝ)^2 + t := by exact_mod_cast h
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < t+1 by positivity)
  have ht : (t : ℝ) ≤ s := Nat.floor_le hs
  have ht' : s < (t : ℝ)+1 := Nat.lt_floor_add_one _
  nlinarith [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr ht'.le)]
