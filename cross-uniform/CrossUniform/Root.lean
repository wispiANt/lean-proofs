module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Ring

@[expose] public section

namespace CrossUniform.Numeric

/-- Existence of a nonnegative root using only order completeness.
This avoids the topology imports for continuity of the square root. -/
theorem exists_root {a : ℝ} (ha : 0 ≤ a) : ∃ x : ℝ, 0 ≤ x ∧ x^2 = a := by
  let S : Set ℝ := {x | 0 ≤ x ∧ x^2 ≤ a}
  have hz : (0:ℝ) ∈ S := ⟨le_rfl,by simpa⟩
  have hb : BddAbove S := by
    refine ⟨a+1,fun y hy => ?_⟩
    have := hy.2
    nlinarith [sq_nonneg (y-1)]
  let x := sSup S
  have hx : 0 ≤ x := le_csSup hb hz
  refine ⟨x,hx,le_antisymm ?_ ?_⟩
  · by_contra! h
    let e := (x^2-a)/(2*x+1)
    have hd : 0 < 2*x+1 := by linarith
    have he : 0 < e := div_pos (sub_pos.mpr h) hd
    have eq : e*(2*x+1) = x^2-a := div_mul_cancel₀ _ hd.ne'
    have hl : e ≤ x := le_of_mul_le_mul_right (by nlinarith) hd
    have hm : x ≤ x-e := by
      refine csSup_le ⟨0,hz⟩ ?_
      intro y hy
      have := hy.2
      by_contra! hh
      nlinarith [mul_pos (sub_pos.mpr hh) (show 0 < y+(x-e) by linarith)]
    linarith
  · by_contra! h
    let e := (a-x^2)/(2*x+1+(a-x^2))
    have hd : 0 < 2*x+1+(a-x^2) := by linarith
    have he : 0 < e := div_pos (sub_pos.mpr h) hd
    have eq : e*(2*x+1+(a-x^2)) = a-x^2 := div_mul_cancel₀ _ hd.ne'
    have hl : e ≤ 1 := (div_le_iff₀ hd).mpr (by linarith)
    have hm : x+e ∈ S := ⟨by linarith,by nlinarith [mul_pos he (sub_pos.mpr h)]⟩
    exact (le_csSup hb hm : x+e ≤ x).not_gt (by linarith)

noncomputable def root (a : ℝ) := (exists_root (le_max_right a 0)).choose

variable {a b : ℝ}
theorem root_nn (a : ℝ) : 0 ≤ root a := (exists_root (le_max_right a 0)).choose_spec.1

theorem root_sq (ha : 0 ≤ a) : root a ^ 2 = a := by
  exact (exists_root (le_max_right a 0)).choose_spec.2.trans (max_eq_left ha)

theorem root_pos (ha : 0 < a) : 0 < root a := by
  nlinarith [root_sq ha.le,root_nn a]

theorem root_mono (ha : 0 ≤ a) (h : a ≤ b) : root a ≤ root b := by
  nlinarith [root_sq ha,root_sq (ha.trans h),root_nn b]

theorem root_mul (ha : 0 ≤ a) (hb : 0 ≤ b) : root (a*b) = root a * root b := by
  have he : (root a * root b)^2 = a*b := by rw [mul_pow,root_sq ha,root_sq hb]
  nlinarith [root_sq (mul_nonneg ha hb),root_nn (a*b),mul_nonneg (root_nn a) (root_nn b)]

@[simp] theorem root_zero : root 0 = 0 := by nlinarith [root_sq (le_refl (0:ℝ))]
@[simp] theorem root_one : root 1 = 1 := by nlinarith [root_sq (zero_le_one : (0:ℝ) ≤ 1),root_nn 1]

end CrossUniform.Numeric
