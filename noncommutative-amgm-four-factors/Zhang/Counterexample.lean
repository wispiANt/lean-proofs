module

public import Zhang.Numerals
public import Zhang.Sharp
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator
namespace Zhang.Counterexample
noncomputable section
set_option maxHeartbeats 2000000

abbrev Two := Mat (Fin 2) ℝ
open scoped AMGMNumerals in
def A : Two := ray (1/10) ![2,1]
open scoped AMGMNumerals in
def B : Two := ray (1/10) ![1,2]
open scoped AMGMNumerals in
def C : Two := ray (1/10) ![1,-2]
open scoped AMGMNumerals in
def D : Two := ray (1/10) ![2,-1]

lemma good (v : Fin 2 → ℝ) (h : v 0 ≠ 0) :
    0 ≤ ray (1/10) v ∧ (ray (1/10) v).rank = 1 := by
  refine ⟨ray_pos (by norm_num) _,le_antisymm ?_ ?_⟩
  · unfold ray
    rw [← smul_vecMulVec]
    exact rank_vecMulVec_le _ _
  · let M := ray (1/10) v
    let R := LinearMap.range M.mulVecLin
    let u : R := ⟨M *ᵥ Pi.single 0 1,Pi.single 0 1,rfl⟩
    have hu : u ≠ 0 := by
      intro e
      have l := congrArg (fun x : R => x.val 0) e
      simp [u,M,ray,vecMulVec,h] at l
    exact (Module.finrank_pos_iff_of_free ℝ R).mpr ⟨u,0,hu⟩

lemma sum : A+B+C+D = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [A,B,C,D,ray,vecMulVec,vecHead,vecTail,one_apply]

lemma value : block A B C D = diagonal ![-24/625,6/625] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [block,Matrix.mul_apply,Fin.sum_univ_succ,A,B,C,D,ray,vecMulVec,diagonal_apply]

lemma norm : ‖block A B C D‖ = 24/625 := by
  rw [value,l2_opNorm_diagonal]
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i
    fin_cases i <;> norm_num
  · simpa using (show (24/625:ℝ) ≤ ‖(![-24/625,6/625] : Fin 2 → ℝ)‖ by
      convert norm_le_pi_norm (![-24/625,6/625] : Fin 2 → ℝ) 0 using 1; norm_num)

theorem rational_counterexample :
    (0 ≤ A ∧ A.rank = 1) ∧ (0 ≤ B ∧ B.rank = 1) ∧ (0 ≤ C ∧ C.rank = 1) ∧
    (0 ≤ D ∧ D.rank = 1) ∧ A+B+C+D = 1 ∧
    (1+Real.sqrt 2)/64 * ‖A+B+C+D‖^4 < ‖block A B C D‖ := by
  refine ⟨good ![2,1] (by norm_num),good ![1,2] (by norm_num),
    good ![1,-2] (by norm_num),good ![2,-1] (by norm_num),sum,?_⟩
  rw [sum,norm_one,one_pow,mul_one,norm]
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
