module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Tactic

@[expose] public section

open Finset

namespace Window.Pairs

noncomputable section

/-- The finite loss identity at a node of the tree, §31.3 and §35.2.
The clip includes every rank at which the greedy cutoff is lost. -/
theorem node_loss_count (J S : ℤ) (clip : Finset ℤ) (h : Ioc J S ⊆ clip) :
    max (S - J) 0 = ∑ z ∈ clip, (if J < z ∧ z ≤ S then (1 : ℤ) else 0) := by
  have hclip : clip.filter (fun z => J < z ∧ z ≤ S) = Ioc J S := by
    ext z
    simp only [mem_filter, mem_Ioc]
    exact ⟨And.right, fun hz => ⟨h (mem_Ioc.mpr hz), hz⟩⟩
  rw [← sum_filter, hclip, sum_const, nsmul_eq_mul, mul_one, Int.card_Ioc]
  omega

/-- The split of the cap loss used by the repaired §31.4b. -/
theorem cap_loss_split (G S J : ℤ) :
    G - min S J = (G - S) + max (S - J) 0 := by
  omega

/-- The integer cutoff argument at the root in the replacement text for
§31.4b, expressed with arbitrary finite probability masses. -/
theorem root_mean_of_integral_tail {Ω : Type*} (S : Finset Ω) (w : Ω → ℝ)
    (X : Ω → ℤ) (z₀ L : ℤ)
    (hw : ∀ x ∈ S, 0 ≤ w x) (hnorm : ∑ x ∈ S, w x = 1)
    (hmax : ∀ x ∈ S, X x ≤ L)
    (htail : ((L : ℝ) - z₀ + 1) * (∑ x ∈ S, if z₀ ≤ X x then w x else 0) ≤ 1) :
    ∑ x ∈ S, w x * (X x : ℝ) ≤ (z₀ : ℝ) := by
  have hu (x : Ω) (hx : x ∈ S) : w x * (X x : ℝ) ≤
      w x * ((z₀ : ℝ) - 1) +
        (if z₀ ≤ X x then w x else 0) * ((L : ℝ) - z₀ + 1) := by
    by_cases h : z₀ ≤ X x
    · rw [ite_eq_left h, ← mul_add]
      have he : (z₀ : ℝ) - 1 + ((L : ℝ) - z₀ + 1) = L := by ring
      rw [he]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hmax x hx) (hw x hx)
    · rw [ite_eq_right h, zero_mul, add_zero]
      apply mul_le_mul_of_nonneg_left _ (hw x hx)
      have hh : X x ≤ z₀ - 1 := by omega
      exact_mod_cast hh
  calc
    _ ≤ ∑ x ∈ S, (w x * ((z₀ : ℝ) - 1) +
        (if z₀ ≤ X x then w x else 0) * ((L : ℝ) - z₀ + 1)) :=
      sum_le_sum hu
    _ = (z₀ : ℝ) - 1 + ((L : ℝ) - z₀ + 1) * ∑ x ∈ S, if z₀ ≤ X x then w x else 0 := by
      rw [sum_add_distrib, ← sum_mul, ← sum_mul, hnorm, one_mul, mul_comm]
    _ ≤ _ := by linarith

end
end Window.Pairs
