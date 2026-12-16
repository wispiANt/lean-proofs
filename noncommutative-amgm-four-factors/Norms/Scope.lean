module

public import Norms.Pair

@[expose] public section

/-! Limits of the two-factor statement. -/
open Matrix Zhang
open scoped MatrixOrder
namespace Recht.Two
noncomputable section

/-- The second inequality of Lai–Lim Proposition 1 as printed, with only
Hermitian hypotheses, already fails for real scalars. -/
theorem scalar_obstruction :
    ∃ a b : ℝ, |(a + b)^2| < 2 * |a*b + b*a| :=
  ⟨1,-1,by norm_num⟩

private abbrev M := Mat (Fin 2) ℝ

private def weighted : Seminorm ℝ M :=
  Seminorm.of (fun X => |X 0 0| + 10 * |X 0 1| + |X 1 0| + |X 1 1|)
    (by
      intro X Y
      simp only [Matrix.add_apply]
      linarith [abs_add_le (X 0 0) (Y 0 0),abs_add_le (X 0 1) (Y 0 1),
        abs_add_le (X 1 0) (Y 1 0),abs_add_le (X 1 1) (Y 1 1)])
    (by intro a X; simp only [Matrix.smul_apply,smul_eq_mul,Real.norm_eq_abs,abs_mul]; ring)

private lemma definite (X : M) (h : weighted X = 0) : X = 0 := by
  change |X 0 0| + 10 * |X 0 1| + |X 1 0| + |X 1 1| = 0 at h
  ext i j
  rw [Matrix.zero_apply,← abs_eq_zero]
  fin_cases i <;> fin_cases j <;> dsimp <;>
    linarith [abs_nonneg (X 0 0),abs_nonneg (X 0 1),abs_nonneg (X 1 0),abs_nonneg (X 1 1)]

/-- A definite weighted entrywise norm can reverse the comparison, even for PSD inputs. -/
theorem arbitrary_norm_fails :
    ∃ (N : Seminorm ℝ (Mat (Fin 2) ℝ)) (A : Fin 2 → Mat (Fin 2) ℝ),
      (∀ X, N X = 0 → X = 0) ∧ (∀ i, 0 ≤ A i) ∧
      N ((avg 2 • S A)^2) < N (((2:ℝ)*(2-1))⁻¹ • F₂ A) := by
  let A : Fin 2 → M := ![!![1,1;1,1],!![1,-1;-1,2]]
  refine ⟨weighted,A,definite,?_,?_⟩
  · intro i
    fin_cases i
    · convert (posSemidef_vecMulVec_self_star ![(1:ℝ),1]).nonneg using 1
      ext j k; fin_cases j <;> fin_cases k <;> norm_num [vecMulVec,A]
    · convert ((posSemidef_vecMulVec_self_star ![(1:ℝ),-1]).add
        (posSemidef_vecMulVec_self_star ![(0:ℝ),1])).nonneg using 1
      ext j k; fin_cases j <;> fin_cases k <;> norm_num [vecMulVec,A]
  · have s : (avg 2 • S A)^2 = (!![(1:ℝ),0;0,9/4] : M) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [sq,avg,S,A,Fin.sum_univ_two,Matrix.mul_apply]
    have f : ((2:ℝ)*(2-1))⁻¹ • F₂ A = (!![(0:ℝ),1/2;1/2,1] : M) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [F₂,A,Fin.sum_univ_two,Matrix.mul_apply]
    rw [s,f]
    have w (X : M) : weighted X = |X 0 0| + 10 * |X 0 1| + |X 1 0| + |X 1 1| := rfl
    norm_num [w]
