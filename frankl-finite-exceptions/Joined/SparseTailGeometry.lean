module

public import Joined.SparseProfileCutoff
public import Joined.SparseTailDecomposition

@[expose] public section

/-! Geometry of either tail after centering and standardizing. -/

open Finset

noncomputable section

namespace Diffuse

theorem split_tail_geometry (μ σ c : ℝ) (h k : ℕ) (hσ : 0 < σ) (hk : k ≤ h)
    (hμ : (h : ℝ)/3 ≤ μ ∧ μ ≤ (h : ℝ)/2) (hc : 0 ≤ c ∧ c ≤ 1/3)
    (right : Bool) (hk' : if right then μ ≤ k else (k : ℝ) ≤ μ) :
    let a := (if right then (k : ℝ)-μ else μ-(k : ℝ))/σ
    let δ := 1/σ
    let T := c*h/σ
    let N := if right then h+1-k else k+1
    let f (j : ℕ) := if right then k+j else k-j
    let S := (range N).filter (fun j : ℕ => |(f j : ℝ)-μ| < c*h)
    0 ≤ a ∧ (∀ j ∈ range N, |(f j : ℝ)-μ|/σ = a+δ*j) ∧
      (∀ j ∉ S, T ≤ a+δ*j) := by
  intro a δ T N f S
  have hδ : 0 ≤ δ := by positivity
  have ha : 0 ≤ a := by
    apply div_nonneg _ hσ.le
    cases right <;> simp_all
  have he (j : ℕ) (hj : j ∈ range N) : |(f j : ℝ)-μ|/σ = a+δ*j := by
    cases right
    · have hj' : j ≤ k := by simpa [N,Nat.lt_succ_iff] using hj
      change |((k-j : ℕ) : ℝ)-μ|/σ = (μ-(k:ℝ))/σ + (1/σ)*j
      rw [Nat.cast_sub hj', abs_of_nonpos (by simp at hk'; linarith [Nat.cast_nonneg (α := ℝ) j])]
      ring
    · change |((k+j : ℕ) : ℝ)-μ|/σ = ((k:ℝ)-μ)/σ + (1/σ)*j
      rw [Nat.cast_add, abs_of_nonneg (by simp at hk'; linarith [Nat.cast_nonneg (α := ℝ) j])]
      ring
  have houtside (j : ℕ) (hj : N ≤ j) : T ≤ a+δ*j := by
    have hch := mul_le_mul_of_nonneg_right hc.2 (Nat.cast_nonneg (α := ℝ) h)
    cases right
    · have hj' : (k : ℝ)+1 ≤ j := by exact_mod_cast (show k+1 ≤ j from hj)
      change c*h/σ ≤ (μ-(k:ℝ))/σ+(1/σ)*j
      rw [one_div_mul_eq_div, ← add_div, div_le_div_iff_of_pos_right hσ]
      linarith [hμ.1]
    · have hj' : (h : ℝ)+1 ≤ (k : ℝ)+(j : ℝ) := by
        exact_mod_cast (show h+1 ≤ k+j by change h+1-k ≤ j at hj; omega)
      change c*h/σ ≤ ((k:ℝ)-μ)/σ+(1/σ)*j
      rw [one_div_mul_eq_div, ← add_div, div_le_div_iff_of_pos_right hσ]
      linarith [hμ.2, Nat.cast_nonneg (α := ℝ) h]
  refine ⟨ha,he,fun j hj => ?_⟩
  by_cases hj' : j ∈ range N
  · rw [← he j hj',div_le_div_iff_of_pos_right hσ]
    exact le_of_not_gt (fun hc' => hj (mem_filter.mpr ⟨hj',hc'⟩))
  · exact houtside j (Nat.not_lt.mp (fun h => hj' (mem_range.mpr h)))

end Diffuse
