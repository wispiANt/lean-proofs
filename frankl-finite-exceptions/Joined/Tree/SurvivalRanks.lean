module

public import Mathlib.Tactic
public import Joined.WindowMerge.SplitMean

@[expose] public section

open Finset MeasureTheory WindowMerge
open scoped BigOperators Interval

namespace WindowTree

/-- A real threshold in the unit interval ending at integer rank i has
exactly the survival probability at that rank. -/
theorem integer_cutoff_survival_spread {Ω : Type*} [Fintype Ω] (w : Ω → ℝ)
    (X : Ω → ℤ) (i : ℤ) (x : ℝ) (hl : (i : ℝ)-1 < x) (hr : x ≤ i) :
    cutoffSurvivalSpread w (fun o => (X o : ℝ)) x =
      cutoffSurvivalSpread w (fun o => (X o : ℝ)) i := by
  have he (o : Ω) : x ≤ (X o : ℝ) ↔ (i : ℝ) ≤ (X o : ℝ) := by
    refine ⟨fun h => ?_, hr.trans⟩
    by_contra hn
    have hz : X o < i := by exact_mod_cast lt_of_not_ge hn
    have hz' : (X o : ℝ) ≤ ((i-1 : ℤ) : ℝ) := by exact_mod_cast (show X o ≤ i-1 by omega)
    push_cast at hz'
    linarith
  have ht : cutoffTail w (fun o => (X o : ℝ)) x =
      cutoffTail w (fun o => (X o : ℝ)) i := by
    unfold cutoffTail
    exact sum_congr rfl (fun o _ => by simp only [he o])
  simp only [cutoffSurvivalSpread, ht]

/-- Integrality identifies the discrete square-root survival sum with
an interval integral. This identity holds even below unit moment scale. -/
theorem integer_survival_spread_sum {Ω : Type*} [Fintype Ω] (w : Ω → ℝ)
    (X : Ω → ℤ) (lo : ℤ) (n : ℕ) :
    (∑ i ∈ range n, cutoffSurvivalSpread w (fun o => (X o : ℝ)) ((lo : ℝ)+i+1)) =
      ∫ x in (lo : ℝ)..((lo : ℝ)+n), cutoffSurvivalSpread w (fun o => (X o : ℝ)) x := by
  let F := cutoffSurvivalSpread w (fun o => (X o : ℝ))
  let a (i : ℕ) := (lo : ℝ)+i
  have hstep (i : ℕ) : Set.EqOn F (fun _ => F (a (i+1))) (Set.uIoo (a i) (a (i+1))) := by
    have ha : a i ≤ a (i+1) := by dsimp [a]; push_cast; linarith
    rw [Set.uIoo_of_le ha]
    intro x hx
    have hc : (((lo+(i:ℤ)+1 : ℤ)) : ℝ) = a (i+1) := by dsimp [a]; push_cast; ring
    rw [← hc]
    apply integer_cutoff_survival_spread w X
    · rw [hc]
      have h := hx.1
      dsimp [a] at h ⊢
      push_cast
      linarith
    · rw [hc]; exact hx.2.le
  have hint (i : ℕ) : IntervalIntegrable F volume (a i) (a (i+1)) :=
    (intervalIntegrable_const (c := F (a (i+1)))).congr_uIoo (hstep i).symm
  calc
    _ = ∑ i ∈ range n, ∫ x in a i..a (i+1), F x := by
      refine sum_congr rfl (fun i _ => ?_)
      rw [intervalIntegral.integral_congr_uIoo (hstep i),intervalIntegral.integral_const]
      have hd : a (i+1)-a i = 1 := by dsimp [a]; push_cast; ring
      rw [hd,one_smul]
      congr 1
      dsimp [a]
      push_cast
      ring
    _ = ∫ x in a 0..a n, F x :=
      intervalIntegral.sum_integral_adjacent_intervals (fun i _ => hint i)
    _ = _ := by simp [F,a]

/-- The exact discrete spread bound used in the mean estimate (24.2). -/
theorem integer_survival_spread_bound {Ω : Type*} [Fintype Ω] (w : Ω → ℝ)
    (X : Ω → ℤ) (lo : ℤ) (n : ℕ) (hw : ∀ o, 0 ≤ w o) (hn : ∑ o, w o = 1)
    (m s h : ℝ) (hs : 0 ≤ s) (hh : 2 < h)
    (hm : ∑ o, w o * |(X o : ℝ)-m|^h ≤ s^h) :
    (∑ i ∈ range n, cutoffSurvivalSpread w (fun o => (X o : ℝ)) ((lo : ℝ)+i+1)) ≤
      (2+4/(h-2))*s := by
  rw [integer_survival_spread_sum]
  exact cutoff_spread_interval_bound w (fun o => (X o : ℝ)) hw hn m s h
    lo ((lo : ℝ)+n) (le_add_of_nonneg_right (Nat.cast_nonneg n)) hs hh hm

end WindowTree
