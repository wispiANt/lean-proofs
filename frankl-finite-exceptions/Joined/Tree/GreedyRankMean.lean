module

public import Joined.Tree.DiscreteMergeMean

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowTree

/-- Compare the realized second cutoff with its fixed-start marginal.
Each summand compares the two tests at the same ranks and changes only
the starting position used for the second test. -/
theorem greedy_mean_fixed_start {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (X Yref : Ω → ℕ) (Y : Ω → ℕ → ℕ) (N D : ℕ)
    (hx : ∀ o, X o ≤ N) (hy : ∀ o i, Y o i ≤ D) (href : ∀ o, Yref o ≤ D)
    (q : ℕ → ℕ → ℕ → ℝ)
    (hq : ∀ t i j, q t i j = ∑ o, w o * (if i ≤ X o ∧ j+1 ≤ Y o t then (1 : ℝ) else 0))
    (hmarginal : ∀ j, q 0 0 j = ∑ o, w o * (if j+1 ≤ Yref o then (1 : ℝ) else 0)) :
    (∑ o, w o * ((X o : ℝ)+Y o (X o)))-(∑ o, w o*(X o : ℝ))-(∑ o, w o*(Yref o : ℝ)) =
      ∑ j ∈ range D, ∑ i ∈ range N, (q (i+1) (i+1) j-q i (i+1) j) := by
  let disjoint i j := q i i j
  let overlap i j := q (i-1) i j
  have hf : ∀ i j, overlap (i+1) j = q i (i+1) j := by simp [overlap]
  have hlast (j : ℕ) : overlap (N+1) j = 0 := by
    rw [hf,hq]
    exact sum_eq_zero fun o _ => by simp [not_le.mpr (Nat.lt_succ_of_le (hx o))]
  have hjoint (i j : ℕ) :
      (∑ o, w o * (if X o = i ∧ j+1 ≤ Y o (X o) then (1 : ℝ) else 0)) =
        disjoint i j-overlap (i+1) j := by
    rw [show disjoint i j = q i i j by rfl,hf,hq,hq,← sum_sub_distrib]
    refine sum_congr rfl fun o _ => ?_
    rcases lt_trichotomy (X o) i with h | h | h
    · simp [show X o ≠ i by omega,show ¬ i ≤ X o by omega,show ¬ i+1 ≤ X o by omega]
    · simp [h]
    · simp [show X o ≠ i by omega,show i ≤ X o by omega,show i+1 ≤ X o by omega]
  rw [greedy_mean_overlap_sum w X (fun o => Y o (X o)) Yref N D hx
    (fun o => hy o (X o)) href disjoint overlap hmarginal hlast
    (fun i _ j _ => hjoint i j)]
  simp [disjoint,hf]

end WindowTree
