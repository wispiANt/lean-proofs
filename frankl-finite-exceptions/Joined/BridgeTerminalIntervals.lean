module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.List.TakeDrop
public import Joined.BridgeCountInnovation

@[expose] public section

/-! Terminal block geometry and endpoint spacing in §3.2. -/

open Finset

namespace Diffuse

/-- The lengths of the left-to-right terminal intervals in a balanced
bisection stopped at length below twice the resolution. -/
def bridgeBlockLengths (r l : ℕ) : List ℕ :=
  if l < 2*r ∨ l ≤ 1 then [l] else
    bridgeBlockLengths r (l/2) ++ bridgeBlockLengths r (l-l/2)
termination_by l
decreasing_by all_goals omega

theorem bridgeBlockLengths_sum (r l : ℕ) : (bridgeBlockLengths r l).sum = l := by
  induction l using Nat.strong_induction_on with
  | _ l ih =>
    rw [bridgeBlockLengths]
    by_cases h : l < 2*r ∨ l ≤ 1
    · simp [h]
    · rw [ite_eq_right h,List.sum_append,ih _ (by omega),ih _ (by omega)]
      omega

theorem bridgeBlockLengths_bounds (r l : ℕ) (hr : 0 < r) (hl : r ≤ l) :
    ∀ m ∈ bridgeBlockLengths r l, r ≤ m ∧ m < 2*r := by
  induction l using Nat.strong_induction_on with
  | _ l ih =>
    rw [bridgeBlockLengths]
    by_cases h : l < 2*r ∨ l ≤ 1
    · rw [ite_eq_left h]
      intro m hm
      have he := List.mem_singleton.mp hm
      omega
    · rw [ite_eq_right h]
      intro m hm
      rcases List.mem_append.mp hm with h₁|h₂
      · exact ih _ (by omega) (by omega) m h₁
      · exact ih _ (by omega) (by omega) m h₂

/-- The prefix sums of block lengths are separated by at least the
resolution times the number of intervening blocks. -/
theorem bridgeBlockEnd_spacing (L : List ℕ) (r : ℕ)
    (hr : ∀ m ∈ L, r ≤ m) (i j : ℕ) (hij : i ≤ j) (hj : j ≤ L.length) :
    (L.take i).sum+r*(j-i) ≤ (L.take j).sum := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hij ih =>
    have hlt : j < L.length := by omega
    have hstep : (L.take j).sum + r ≤ (L.take (j+1)).sum := by
      rw [List.take_succ_eq_append_getElem hlt,List.sum_append,List.sum_singleton]
      exact Nat.add_le_add_left (hr _ (List.getElem_mem _)) _
    have h := ih hlt.le
    have hmul : r*(j+1-i) = r*(j-i)+r := by rw [show j+1-i = j-i+1 by omega,Nat.mul_add,mul_one]
    omega

/-- The logarithmic weight changes by at most a fixed additive constant
between any label in a terminal block and a nearby endpoint. -/
theorem bridge_terminal_log_comparison (M r i j : ℕ) (hr : 0 < r) (hi : i ≤ M) (hj : j ≤ M)
    (h₁ : i ≤ j+2*r) (h₂ : j ≤ i+2*r) :
    Real.log (2+(min i (M-i):ℕ)/(r:ℝ)) ≤
      Real.log (2+(min j (M-j):ℕ)/(r:ℝ)) + Real.log 2 := by
  have he : min i (M-i) ≤ min j (M-j)+2*r := by
    rcases le_total j (M-j) with h|h
    · rw [min_eq_left h]
      exact (min_le_left _ _).trans h₁
    · rw [min_eq_right h]
      exact (min_le_right _ _).trans (by omega)
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hc : ((min i (M-i):ℕ):ℝ) ≤ ((min j (M-j):ℕ):ℝ)+2*r := by exact_mod_cast he
  have hp : 0 < 2+(min j (M-j):ℕ)/(r:ℝ) := by positivity
  rw [← Real.log_mul hp.ne' (by norm_num : (2:ℝ) ≠ 0)]
  apply Real.log_le_log (by positivity)
  have h := div_le_div_of_nonneg_right hc hr'.le
  rw [add_div, mul_div_cancel_right₀ _ hr'.ne'] at h
  nlinarith only [h,show 0 ≤ (min j (M-j):ℕ)/(r:ℝ) by positivity]

end Diffuse
