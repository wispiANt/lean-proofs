module

public import Init.Data.Fin.MinMax
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

open scoped BigOperators

namespace WindowMerge

noncomputable section

/-- A mark history records its first visible grid index, using the next
index as the state for a mark that has not yet appeared. -/
def gridMarkHistory {n : ℕ} (j : Fin (n+1)) (b : Fin (n+2)) : Fin (n+2) :=
  min b j.succ

/-- The one-coordinate compensated indicator at a grid time with
cumulative mark probability `p j`. -/
def gridMarkCompensator {n : ℕ} (p : Fin (n+1) → ℝ)
    (j : Fin (n+1)) (b : Fin (n+2)) : ℝ :=
  1 - (if j.val < b.val then 1 else 0)/(1-p j)

theorem grid_mark_history_prefix {n : ℕ} {j k : Fin (n+1)} (hk : k ≤ j)
    {x y : Fin (n+2)} (h : gridMarkHistory j x = gridMarkHistory j y) :
    gridMarkHistory k x = gridMarkHistory k y := by
  have hkj : k.succ ≤ j.succ := by simpa using hk
  have he (b : Fin (n+2)) : gridMarkHistory k (gridMarkHistory j b) = gridMarkHistory k b := by
    simp [gridMarkHistory, min_assoc, min_eq_right hkj]
  rw [← he x, ← he y, h]

theorem grid_mark_compensator_history {n : ℕ} (p : Fin (n+1) → ℝ)
    (j : Fin (n+1)) (b : Fin (n+2)) :
    gridMarkCompensator p j (gridMarkHistory j b) = gridMarkCompensator p j b := by
  have he : j.val < (gridMarkHistory j b).val ↔ j.val < b.val := by
    simp [gridMarkHistory, lt_min_iff]
  simp only [gridMarkCompensator, he]

/-- The finite one-mark law has the compensated conditional mean on
every censored history fiber, including its survival fiber. -/
theorem grid_mark_conditional_mean {n : ℕ} (w : Fin (n+2) → ℝ)
    (p : Fin (n+1) → ℝ) (hsum : ∑ b, w b = 1)
    (hcdf : ∀ j, (∑ b, if b.val ≤ j.val then w b else 0) = p j)
    (hp : ∀ j, p j < 1) (j : Fin (n+1)) (h : Fin (n+2)) :
    (∑ b, if gridMarkHistory j b = h then
      w b*gridMarkCompensator p (Fin.last n) b else 0) =
      gridMarkCompensator p j h*(∑ b, if gridMarkHistory j b = h then w b else 0) := by
  classical
  let N := Fin.last n
  have htail (k : Fin (n+1)) : (∑ b, if k.val < b.val then w b else 0) = 1-p k := by
    have he (b : Fin (n+2)) :
        (if k.val < b.val then w b else 0)+(if b.val ≤ k.val then w b else 0) = w b := by
      by_cases hb : k.val < b.val
      · simp [hb, not_le.mpr hb]
      · simp [hb, le_of_not_gt hb]
    have he' := Finset.sum_congr (s₁ := Finset.univ) rfl (fun b _ => he b)
    rw [Finset.sum_add_distrib, hcdf, hsum] at he'
    linarith
  rcases lt_trichotomy h j.succ with hlt | heq | hgt
  · have hh : h.val ≤ j.val := by
      change h.val < j.val+1 at hlt
      omega
    have hlast : h.val ≤ n := by omega
    have hf (b : Fin (n+2)) : gridMarkHistory j b = h ↔ b = h := by
      constructor
      · intro hb
        unfold gridMarkHistory at hb
        by_cases hc : b ≤ j.succ
        · rwa [min_eq_left hc] at hb
        · rw [min_eq_right (le_of_not_ge hc)] at hb
          exact (ne_of_lt hlt hb.symm).elim
      · rintro rfl
        exact min_eq_left hlt.le
    simp [hf, gridMarkCompensator, not_lt.mpr hh, not_lt.mpr hlast, N]
  · subst h
    have hf (b : Fin (n+2)) : gridMarkHistory j b = j.succ ↔ j.val < b.val := by
      change min b j.succ = j.succ ↔ j.val < b.val
      constructor
      · intro hb
        have hc : j.succ ≤ b := hb ▸ min_le_left _ _
        change j.val+1 ≤ b.val at hc
        omega
      · intro hb
        exact min_eq_right (show j.val+1 ≤ b.val by omega)
    have hterm (b : Fin (n+2)) :
        (if j.val < b.val then w b*gridMarkCompensator p N b else 0) =
          (if j.val < b.val then w b else 0) -
            (if N.val < b.val then w b else 0)/(1-p N) := by
      by_cases hN : N.val < b.val
      · have hj : j.val < b.val := by dsimp [N] at hN; omega
        simp only [hj,hN,gridMarkCompensator,ite_true]
        ring
      · by_cases hj : j.val < b.val <;> simp [hj,hN,gridMarkCompensator]
    simp_rw [hf]
    change (∑ b, if j.val < b.val then w b*gridMarkCompensator p N b else 0) =
      gridMarkCompensator p j j.succ*(∑ b, if j.val < b.val then w b else 0)
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, htail, htail, gridMarkCompensator]
    simp only [Fin.val_succ, Nat.lt_add_one, ite_true]
    field_simp [(sub_pos.mpr (hp j)).ne', (sub_pos.mpr (hp N)).ne']
    <;> ring
  · have hf (b : Fin (n+2)) : gridMarkHistory j b ≠ h := fun hh =>
      (not_le_of_gt hgt) (hh ▸ min_le_right _ _)
    simp [hf]

end
end WindowMerge
