module

public import Zhang.Bounds
public import Mathlib.Tactic.FinCases

@[expose] public section

open Matrix
open scoped MatrixOrder ComplexOrder
namespace Zhang
noncomputable section
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {n K : Type*} [Fintype n] [DecidableEq n] [RCLike K]
variable {P E Q F : Mat n K} {r : ℝ}

def half (P E : Mat n K) := (1/2:ℝ) • (P+E)

lemma recover (P E : Mat n K) :
    half P E + half P (-E) = P ∧ half P E - half P (-E) = E := by
  unfold half
  constructor <;> module

lemma Data.recover (d : Data P E Q F) :
    0 ≤ half P E ∧ 0 ≤ half Q F ∧ 0 ≤ half Q (-F) ∧ 0 ≤ half P (-E) ∧
    half P E + half Q F + half Q (-F) + half P (-E) ≤ 1 ∧
    (4:ℝ) • block (half P E) (half Q F) (half Q (-F)) (half P (-E)) = word P E Q F := by
  have a : (0:ℝ) ≤ 1/2 := by norm_num
  refine ⟨(d.pe.posSemidef.smul a).nonneg,(d.qf.posSemidef.smul a).nonneg,
    ?_,?_,?_,?_⟩
  · simpa [half,sub_eq_add_neg] using (d.mf.posSemidef.smul a).nonneg
  · simpa [half,sub_eq_add_neg] using (d.me.posSemidef.smul a).nonneg
  · apply sub_nonneg.mp
    convert d.slack using 1
    unfold half
    module
  · rw [← expansion,(Zhang.recover P E).1,(Zhang.recover P E).2,
      (Zhang.recover Q F).1,(Zhang.recover Q F).2]

lemma mkData (a : 0 ≤ P+E) (b : 0 ≤ P-E) (g : 0 ≤ Q+F) (h : 0 ≤ Q-F)
    (s : 0 ≤ 1-P-Q) : Data P E Q F := by
  refine ⟨?_,?_,a,b,g,h,s⟩
  · convert ((add_nonneg a b).posSemidef.smul (show (0:ℝ) ≤ 1/2 by norm_num)).nonneg using 1
    module
  · convert ((add_nonneg g h).posSemidef.smul (show (0:ℝ) ≤ 1/2 by norm_num)).nonneg using 1
    module

def ray (a : ℝ) (v : n → ℝ) := a • vecMulVec v v
lemma ray_pos {a : ℝ} (ha : 0 ≤ a) (v : n → ℝ) : 0 ≤ ray a v := by
  simpa [ray] using ((posSemidef_vecMulVec_self_star v).smul ha).nonneg

def negP (r : ℝ) : Mat (Fin 3) ℝ := !![r,0,0;0,1/3,0;0,0,0]
def negE (e : ℝ) : Mat (Fin 3) ℝ := !![0,e,0;e,0,0;0,0,0]
def negF (b : ℝ) : Mat (Fin 3) ℝ := !![0,0,b;0,0,0;b,0,0]

lemma negPE (e : ℝ) (he : e^2 = r/3) : 0 ≤ negP r + negE e := by
  convert ray_pos (show (0:ℝ) ≤ 3 by norm_num) ![e,1/3,0] using 1
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [negP,negE,ray,vecMulVec] <;> nlinarith

lemma negQF (b : ℝ) (hb : b^2 = 1-r) : 0 ≤ 1-negP r + negF b := by
  convert add_nonneg (ray_pos (show (0:ℝ) ≤ 1 by norm_num) ![b,0,1])
    (ray_pos (show (0:ℝ) ≤ 2/3 by norm_num) ![0,1,0]) using 1
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [negP,negF,ray,vecMulVec,one_apply]; nlinarith

theorem negative_model (hr : Root r) :
    ∃ P E Q F : Mat (Fin 3) ℝ, Data P E Q F ∧ P+Q = 1 ∧
      word P E Q F *ᵥ ![1,0,0] = -(f r • ![1,0,0]) := by
  let e := Real.sqrt (r/3)
  let b := Real.sqrt (1-r)
  have he : e^2 = r/3 := Real.sq_sqrt (by linarith [hr.lo])
  have hb : b^2 = 1-r := Real.sq_sqrt (by linarith [hr.hi])
  refine ⟨negP r,negE e,1-negP r,negF b,mkData (negPE e he) ?_ (negQF b hb) ?_
    (by rw [sub_self]),by abel,?_⟩
  · convert negPE (-e) (by rw [neg_sq,he]) using 1
    ext i j; fin_cases i <;> fin_cases j <;> simp [negE,sub_eq_add_neg]
  · convert negQF (-b) (by rw [neg_sq,hb]) using 1
    ext i j; fin_cases i <;> fin_cases j <;> simp [negF,sub_eq_add_neg]
  · simp only [word,sub_mulVec,← mulVec_mulVec,one_mulVec]
    funext i
    fin_cases i <;> simp only [negP,negE,negF,mulVec,dotProduct,Fin.sum_univ_succ,
      Pi.sub_apply,Pi.neg_apply,Pi.smul_apply,smul_eq_mul,Matrix.cons_val_zero,
      Matrix.cons_val_succ,Matrix.of_apply,zero_mul,mul_zero,add_zero,zero_add] <;>
      norm_num [f,k]; ring_nf; simp [he,hb]; ring
