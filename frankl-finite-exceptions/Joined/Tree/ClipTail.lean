module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

@[expose] public section

namespace WindowTree

/-- At the growing clip, the positive tail is little-oh of the
first error scale and the boundary rejection contributes O(B).
These are the finite estimates before sending A = s/B to infinity. -/
theorem growingClip_probability_scale (s B L C U d : ℝ) (p : ℕ)
    (hs : 0 < s) (hB : 0 < B) (hC : 0 ≤ C) (hp : 1 ≤ p)
    (hL : s * (s/B)^(1/50 : ℝ) ≤ L)
    (hU : U ≤ C * s * (s/L)^p)
    (hd : d ≤ C * ((s/L)^p + B/L)) :
    U ≤ C*B*(s/B)^(1-(p : ℝ)/50) ∧
      L*d ≤ C*B*(1 + (s/B)^(1-((p-1 : ℕ) : ℝ)/50)) := by
  let A := s/B
  let ρ := A^(1/50 : ℝ)
  have hA : 0 < A := div_pos hs hB
  have hρ : 0 < ρ := Real.rpow_pos_of_pos hA _
  have hL' : 0 < L := (mul_pos hs hρ).trans_le hL
  have hdivide : s / L ≤ ρ⁻¹ := by
    rw [← one_div, div_le_div_iff₀ hL' hρ, one_mul]
    exact hL
  have hpower (j : ℕ) : s * (s/L)^j ≤ B * A^(1-(j : ℝ)/50) := calc
    _ ≤ s * (ρ⁻¹)^j :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hdivide _) hs.le
    _ = B * A^(1-(j : ℝ)/50) := by
      have hx : B*A = s := by dsimp [A]; field_simp
      have hrho : ρ^j = A^((j : ℝ)/50) := by
        dsimp [ρ]
        rw [← Real.rpow_mul_natCast hA.le]
        congr 1
        ring
      rw [inv_pow, hrho, ← Real.rpow_neg hA.le, ← hx, mul_assoc,
        show A * A^(-((j : ℝ)/50)) = A^(1-((j : ℝ)/50)) by
          rw [sub_eq_add_neg, Real.rpow_add hA, Real.rpow_one]]
  refine ⟨hU.trans ?_, ?_⟩
  · rw [mul_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hpower p) hC
  · have hmul := mul_le_mul_of_nonneg_left hd hL'.le
    have hcut : L * (s/L)^p = s * (s/L)^(p-1) := by
      conv_lhs => rw [show p = p-1+1 from (Nat.sub_add_cancel hp).symm, pow_succ]
      field_simp
    calc
      _ ≤ _ := hmul
      _ = C * (B + s * (s/L)^(p-1)) := by
        rw [mul_left_comm L, mul_add, hcut, mul_div_cancel₀ _ hL'.ne']
        ring
      _ ≤ C * (B + B * A^(1-((p-1 : ℕ) : ℝ)/50)) :=
        mul_le_mul_of_nonneg_left (add_le_add_right (hpower (p-1)) B) hC
      _ = _ := by ring

end WindowTree
