module

public import Mathlib.Algebra.Order.Floor.Semiring
public import Joined.SparseNormalization

@[expose] public section

/-! Indexing the two lattice halves around the real split mean. -/

open Finset

namespace Diffuse

/-- On each side of the mean the standardized atom positions are a
nonnegative arithmetic progression of the same mesh. -/
theorem split_lattice_index (μ σ : ℝ) (hσ : 0 < σ) (h : ℕ)
    (hμ₀ : 0 ≤ μ) (hμ : μ ≤ h) (q : ℕ → ℝ) :
    let m := ⌈μ⌉₊
    let δ := 1/σ
    let a := ((m : ℝ)-μ)/σ
    let b := (μ+1-(m : ℝ))/σ
    (0 ≤ a ∧ a ≤ δ) ∧ (0 ≤ b ∧ b ≤ δ) ∧ m ≤ h ∧
      (∑ k ∈ range (h+1), q k) =
        (∑ j ∈ range m, q (m-1-j)) + (∑ j ∈ range (h+1-m), q (m+j)) ∧
      (∀ j : ℕ, ((m+j : ℕ) - μ)/σ = a + δ*j) ∧
      (∀ j < m, ((m-1-j : ℕ)-μ)/σ = -(b + δ*j)) := by
  intro m δ a b
  have hm : m ≤ h := Nat.ceil_le.mpr hμ
  have hm' : μ ≤ (m : ℝ) := Nat.le_ceil _
  have hm'' : (m : ℝ) < μ+1 := Nat.ceil_lt_add_one hμ₀
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,hm,?_,?_,?_⟩
  · exact div_nonneg (sub_nonneg.mpr hm') hσ.le
  · exact div_le_div_of_nonneg_right (by linarith) hσ.le
  · exact div_nonneg (sub_nonneg.mpr hm''.le) hσ.le
  · exact div_le_div_of_nonneg_right (by linarith) hσ.le
  · conv_lhs => rw [show h+1=m+(h+1-m) by omega, sum_range_add]
    rw [sum_range_reflect]
  · intro j
    dsimp only [a,δ]
    push_cast
    ring
  · intro j hj
    dsimp only [b,δ]
    rw [Nat.cast_sub (by omega : j ≤ m-1), Nat.cast_sub (by omega : 1 ≤ m)]
    norm_num
    ring

end Diffuse
