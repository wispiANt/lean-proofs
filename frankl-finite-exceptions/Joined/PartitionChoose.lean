module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Tactic

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowCompare

/-- Finite selection by a sum of squared error budgets. A candidate with
positive acceptance indicator survives every test whose normalized squared
error is charged to the budget. -/
theorem partition_choose_by_square_budget {Ω ι : Type*} (S : Finset Ω) (I : Finset ι)
    (accepted : Ω → Prop) [DecidablePred accepted] (err : ι → Ω → ℝ) (tol : ι → ℝ)
    (hTol : ∀ i ∈ I, 0 < tol i)
    (h : (∑ i ∈ I, (𝔼 X ∈ S, (err i X)^2) / (tol i)^2) <
      𝔼 X ∈ S, if accepted X then (1 : ℝ) else 0) :
    ∃ X ∈ S, accepted X ∧ ∀ i ∈ I, |err i X| < tol i := by
  classical
  let B (X : Ω) := ∑ i ∈ I, (err i X)^2 / (tol i)^2
  have hb : (𝔼 X ∈ S, B X) =
      ∑ i ∈ I, (𝔼 X ∈ S, (err i X)^2) / (tol i)^2 := by
    simp only [B, expect_sum_comm, div_eq_mul_inv, ← expect_mul]
  by_contra! hnone
  have he (X : Ω) (hX : X ∈ S) : (if accepted X then (1 : ℝ) else 0) ≤ B X := by
    by_cases ha : accepted X
    · rw [ite_eq_left ha]
      obtain ⟨i, hi, herr⟩ := hnone X hX ha
      have hti := hTol i hi
      have hsq : (tol i)^2 ≤ (err i X)^2 := by
        rw [← sq_abs (err i X)]
        exact pow_le_pow_left₀ hti.le herr 2
      have hterm : 1 ≤ (err i X)^2 / (tol i)^2 := by
        rw [le_div_iff₀ (sq_pos_of_pos hti), one_mul]
        exact hsq
      exact hterm.trans (single_le_sum (f := fun j => (err j X)^2 / (tol j)^2)
        (fun _ _ => by positivity) hi)
    · rw [ite_eq_right ha]
      exact sum_nonneg fun _ _ => by positivity
  exact h.not_ge (hb ▸ expect_le_expect he)

/-- The mean-density improvement in the high-link deletion case, once a row
has been selected within the prescribed deviation budget. -/
theorem high_link_density_drop {h b Δ η e b' : ℝ} (hh : 1 < h)
    (hΔ : η ≤ Δ) (he : b + e ≤ η/2) (hη : 0 ≤ η) (he₀ : 0 ≤ e)
    (hb' : b' ≤ b - (Δ-b)/(h-1) + e/h) :
    b' ≤ b - η/(2*h) := by
  have hhpos : 0 < h := by linarith
  have hd : 0 ≤ Δ-b := by linarith
  have hx := div_le_div_of_nonneg_left hd (sub_pos.mpr hh) (by linarith : h-1 ≤ h)
  calc
    _ ≤ b - (Δ-b)/(h-1) + e/h := hb'
    _ ≤ b - (Δ-b)/h + e/h := by linarith
    _ ≤ _ := by
      rw [sub_add, ← sub_div, show η/(2*h) = (η/2)/h by ring]
      gcongr
      linarith

end WindowCompare
