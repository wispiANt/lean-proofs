module

public import Zhang.Models

@[expose] public section

open Matrix
open scoped MatrixOrder ComplexOrder
namespace Zhang
noncomputable section
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

def posP : Mat (Fin 4) ℝ := !![p,0,0,0;0,2/3,0,0;0,0,0,0;0,0,0,0]
def posE (e : ℝ) : Mat (Fin 4) ℝ := !![0,e,0,0;e,0,0,0;0,0,0,0;0,0,0,0]
def posF (b : ℝ) : Mat (Fin 4) ℝ := !![0,0,0,0;0,0,b,0;0,b,0,0;0,0,0,0]
def posQ (t : ℝ) : Mat (Fin 4) ℝ := !![11/86,0,0,t;0,1/3,0,0;0,0,1,0;t,0,0,16/43]

lemma posPE (e : ℝ) (he : e^2 = 2*p/3) : 0 ≤ posP + posE e := by
  convert ray_pos (show (0:ℝ) ≤ 3/2 by norm_num) ![e,2/3,0,0] using 1
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [posP,posE,ray,vecMulVec] <;> nlinarith

lemma posQF (t b : ℝ) (ht : t^2 = 88/1849) (hb : b^2 = 1/3) : 0 ≤ posQ t + posF b := by
  convert add_nonneg (ray_pos (show (0:ℝ) ≤ 43/16 by norm_num) ![t,0,0,16/43])
    (ray_pos (show (0:ℝ) ≤ 1 by norm_num) ![0,b,1,0]) using 1
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [posQ,posF,ray,vecMulVec] <;> nlinarith

lemma posSlack (t : ℝ) (ht : t^2 = 88/1849) : 0 ≤ 1-posP-posQ t := by
  convert ray_pos (show (0:ℝ) ≤ 43/27 by norm_num) ![-t,0,0,27/43] using 1
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [posP,posQ,p,ray,vecMulVec,one_apply] <;> nlinarith

theorem positive_model :
    ∃ P E Q F : Mat (Fin 4) ℝ, Data P E Q F ∧
      word P E Q F *ᵥ ![1,0,0,0] = c • ![1,0,0,0] ∧
      (P+Q) *ᵥ ![0,1,0,0] = ![0,1,0,0] := by
  let e := Real.sqrt (2*p/3)
  let b := Real.sqrt (1/3)
  let t := Real.sqrt (88/1849)
  have he : e^2 = 2*p/3 := Real.sq_sqrt (by norm_num [p])
  have hb : b^2 = 1/3 := Real.sq_sqrt (by norm_num)
  have ht : t^2 = 88/1849 := Real.sq_sqrt (by norm_num)
  refine ⟨posP,posE e,posQ t,posF b,mkData (posPE e he) ?_ (posQF t b ht hb) ?_
    (posSlack t ht),?_,?_⟩
  · convert posPE (-e) (by rw [neg_sq,he]) using 1
    ext i j; fin_cases i <;> fin_cases j <;> simp [posE,sub_eq_add_neg]
  · convert posQF t (-b) ht (by rw [neg_sq,hb]) using 1
    ext i j; fin_cases i <;> fin_cases j <;> simp [posF,sub_eq_add_neg]
  · simp only [word,sub_mulVec,← mulVec_mulVec]
    funext i
    fin_cases i <;> simp only [posP,posE,posF,posQ,mulVec,dotProduct,Fin.sum_univ_succ,
      Pi.sub_apply,Pi.neg_apply,Pi.smul_apply,smul_eq_mul,Matrix.cons_val_zero,
      Matrix.cons_val_succ,Matrix.of_apply,zero_mul,mul_zero,add_zero,zero_add] <;>
      norm_num [c,p]; ring_nf; simp [he,hb,ht,p]; ring
  · funext i
    fin_cases i <;> norm_num [posP,posQ,mulVec,dotProduct,Fin.sum_univ_succ]
