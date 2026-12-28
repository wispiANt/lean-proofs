module

public import Chord.RectangleArithmetic
public import Chord.Packing
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Topology.Constructions.SumProd
public import Mathlib.Topology.Order.DenselyOrdered
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

/-! The exact packed check controls a polynomial on the closed
rectangle, including edges where the homogeneous coordinates diverge. -/

open Set

namespace Chord.Packing

theorem continuous_evaluateTerms (terms : List RectangleTerm) :
    Continuous (fun z : ℝ × ℝ => evaluateTerms terms z.1 z.2) := by
  induction terms with
  | nil => simpa [evaluateTerms] using (continuous_const : Continuous (fun _ : ℝ × ℝ => (0 : ℝ)))
  | cons t ts ih =>
    have ht : Continuous (fun z : ℝ × ℝ => (t.coefficient : ℝ)*z.1^t.xDegree*z.2^t.yDegree) := by
      fun_prop
    change Continuous (fun z : ℝ × ℝ =>
      (t.coefficient : ℝ)*z.1^t.xDegree*z.2^t.yDegree + evaluateTerms ts z.1 z.2)
    exact ht.add ih

theorem evaluateTerms_nonneg_of_nonnegative_rows (dx dy : ℕ)
    (x₀ x₁ y₀ y₁ factor : ℚ) (terms : List RectangleTerm) (rows : List (List ℤ))
    (hx : x₀ < x₁) (hy : y₀ < y₁) (hf : 0 < factor)
    (hdegree : ∀ t ∈ terms, t.xDegree ≤ dx ∧ t.yDegree ≤ dy)
    (hrows : ∀ X Y : ℝ, 1+X ≠ 0 → 1+Y ≠ 0 → polyReal X Y rows =
      (factor : ℝ)*homogeneousTerms terms dx dy ((x₀ : ℝ)+(x₁ : ℝ)*X)
        ((y₀ : ℝ)+(y₁ : ℝ)*Y) (1+X) (1+Y))
    (hc : ∀ r ∈ rows, ∀ a ∈ r, 0 ≤ a)
    {a e : ℝ} (ha : a ∈ Icc (x₀ : ℝ) (x₁ : ℝ)) (he : e ∈ Icc (y₀ : ℝ) (y₁ : ℝ)) :
    0 ≤ evaluateTerms terms a e := by
  have hx' : (x₀ : ℝ) < (x₁ : ℝ) := by exact_mod_cast hx
  have hy' : (y₀ : ℝ) < (y₁ : ℝ) := by exact_mod_cast hy
  have hf' : 0 < (factor : ℝ) := by exact_mod_cast hf
  let T := (fun z : ℝ × ℝ => evaluateTerms terms z.1 z.2) ⁻¹' Ici (0 : ℝ)
  have hT : IsClosed T := isClosed_Ici.preimage (continuous_evaluateTerms terms)
  have hsub : Ioo (x₀ : ℝ) (x₁ : ℝ) ×ˢ Ioo (y₀ : ℝ) (y₁ : ℝ) ⊆ T := by
    rintro ⟨a,e⟩ ⟨ha,he⟩
    let X := (a-(x₀ : ℝ))/((x₁ : ℝ)-a)
    let Y := (e-(y₀ : ℝ))/((y₁ : ℝ)-e)
    have hx₀ : 0 ≤ X := div_nonneg (sub_nonneg.mpr ha.1.le) (sub_nonneg.mpr ha.2.le)
    have hy₀ : 0 ≤ Y := div_nonneg (sub_nonneg.mpr he.1.le) (sub_nonneg.mpr he.2.le)
    have hx₁ : 0 < 1+X := by positivity
    have hy₁ : 0 < 1+Y := by positivity
    have hX : ((x₀ : ℝ)+(x₁ : ℝ)*X)/(1+X) = a := by
      apply (div_eq_iff hx₁.ne').mpr
      dsimp only [X]
      field_simp [(sub_pos.mpr ha.2).ne']
      ring
    have hY : ((y₀ : ℝ)+(y₁ : ℝ)*Y)/(1+Y) = e := by
      apply (div_eq_iff hy₁.ne').mpr
      dsimp only [Y]
      field_simp [(sub_pos.mpr he.2).ne']
      ring
    have h := polyReal_nonneg_of_coefficients hx₀ hy₀ hc
    rw [hrows X Y hx₁.ne' hy₁.ne',
      homogeneousTerms_eq _ _ _ _ _ _ _ hx₁.ne' hy₁.ne' hdegree, hX, hY] at h
    change 0 ≤ evaluateTerms terms a e
    rw [← mul_assoc] at h
    exact nonneg_of_mul_nonneg_right h (mul_pos hf' (mul_pos (pow_pos hx₁ dx) (pow_pos hy₁ dy)))
  have hclosure := closure_minimal hsub hT
  rw [closure_prod_eq,closure_Ioo hx'.ne,closure_Ioo hy'.ne] at hclosure
  exact hclosure (show (a,e) ∈ Icc (x₀ : ℝ) (x₁ : ℝ) ×ˢ Icc (y₀ : ℝ) (y₁ : ℝ) from ⟨ha,he⟩)

end Chord.Packing
