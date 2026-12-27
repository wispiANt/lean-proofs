module

public import Four.CertOrbit
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

open Matrix Finset Zhang Recht Recht.Two Recht.Three
open scoped MatrixOrder ComplexOrder

namespace UI4.Small.Cert
variable {n r : ℕ} [NeZero n]
set_option maxHeartbeats 1200000

def den (n : ℕ) : ℤ := (n-1 : ℤ) * (n-2 : ℤ) * (n-3 : ℤ)
def power2 (x : Poly) := mul x x
def power3 (x : Poly) := mul (power2 x) x
def budget : Poly :=
  let k := localPoly (.k 0)
  let h := localPoly (.h 0)
  let w := localPoly (.w 0)
  let d := D 0
  mul d (sub (scale 20 (power3 (X 0)) ++ scale 78 k) (scale 46 (power2 k)) ++
    scale 16 (power3 k)) ++
    mul w (scale 20 (power3 h) ++ scale 55 (power2 h) ++ scale 60 h) ++ scale 8 (mul d w)

def sumP {n : ℕ} (f : Fin n → Poly) : Poly := (List.ofFn f).flatten

def triple (n : ℕ) : Poly :=
  sumP fun a : Fin n => sumP fun b : Fin n => sumP fun c : Fin n =>
    scale (Gram.numerator n a.val b.val c.val (n == 4))
      (mul (mul (X a.val) (X b.val)) (X c.val))

def target (n : ℕ) := sub (scale (den n) budget)
  (scale 20 (mul (sub (letter 2) (letter 3)) (triple n)))

noncomputable section
variable {m : Type*} [Fintype m] [DecidableEq m]
local notation "M" => Mat m ℂ
lemma cast_den (n : ℕ) : (den n : ℝ) = denom n := by simp [den,denom]

lemma eval_budget (s : ℕ → Slot m ℂ 1) : tr (eval s budget) = bill (s 0) := by
  have k : eval s (localPoly (.k 0)) = (s 0).k := by
    rw [localPoly,eval_sub,eval_one,eval_b,Slot.B,one_smul,sub_sub_cancel]
  have h : eval s (localPoly (.h 0)) = (s 0).h := eval_h s 0
  have w : eval s (localPoly (.w 0)) = (s 0).W := by
    rw [localPoly,eval_sub,eval_X,eval_D]; rfl
  simp only [budget,power2,power3,eval_add,eval_mul,eval_sub,eval_scale,eval_X,eval_D,k,h,w,
    tr_add,tr_smul,Int.cast_ofNat,bill,pow_succ,pow_zero,one_mul]

omit [NeZero n] in
lemma eval_sumP (s : ℕ → Slot m ℂ 1) (f : Fin n → Poly) :
    eval s (sumP f) = ∑ i, eval s (f i) := by
  have h (xs : List Poly) : eval s xs.flatten = (xs.map (eval s)).sum := by
    induction xs with
    | nil => simp [eval]
    | cons x xs ih => rw [List.flatten_cons,eval_add,ih,List.map_cons,List.sum_cons]
  rw [sumP,h,List.map_ofFn,List.sum_ofFn]; rfl

omit [NeZero n] in
lemma den_pos (hn : 4 ≤ n) : 0 < denom n := by
  have e : (4:ℝ) ≤ n := by exact_mod_cast hn
  unfold denom
  exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)

namespace Autos
variable (A : Autos n r) (s : Fin n → Slot m ℂ 1)

lemma family_zero (h : A.Valid) (a : Fin r) (i : Fin n) :
    A.family s a i 0 = s i := by
  have g : index n 0 = 0 := by ext; simp [index]
  rw [family,g,h.fix,h.zero]

lemma eval_triple (h : A.Valid) (hn : 4 ≤ n) (a : Fin r) (i : Fin n) :
    eval (A.family s a i) (triple n) =
      denom n • T (fun j => (s j).X) i := by
  let e := Equiv.ofBijective (A.act a) (Finite.injective_iff_bijective.mp
    (fun _ _ => h.inj a _ _))
  unfold T
  simp only [triple,eval_sumP,eval_scale,eval_mul,eval_X,family,index_val,Finset.smul_sum]
  refine Fintype.sum_equiv e _ _ fun b => Fintype.sum_equiv e _ _ fun c =>
    Fintype.sum_equiv e _ _ fun d => ?_
  simp only [coeff,e,Equiv.ofBijective_apply,h.preserve,smul_smul,
    mul_div_cancel₀ _ (den_pos hn).ne']

lemma eval_target (h : A.Valid) (hn : 4 ≤ n) (a : Fin r) (i : Fin n) :
    tr (eval (A.family s a i) (target n)) =
      denom n * (bill (s i) - 20 * tr (((s i).u - (s i).v) * T (fun j => (s j).X) i)) := by
  rw [target,eval_sub,eval_scale,eval_scale,eval_mul,eval_sub,
    show eval (A.family s a i) (letter 2) = _ from eval_u (A.family s a i) 0,
    show eval (A.family s a i) (letter 3) = _ from eval_v (A.family s a i) 0,
    eval_triple A s h hn,Matrix.mul_smul,tr_sub,tr_smul,tr_smul,tr_smul,eval_budget,
    family_zero A s h,cast_den,Int.cast_ofNat]
  ring

def avg (x : Poly) : ℝ := ∑ a, ∑ i, tr (eval (A.family s a i) x)

lemma target_identity (h : A.Valid) (hn : 4 ≤ n) :
    A.avg s (target n) = r * denom n * ((∑ i, bill (s i)) - score T s) := by
  simp only [avg,eval_target A s h hn,← mul_sum,sum_sub_distrib,score,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul,mul_assoc]
  ring

end Autos
end
end UI4.Small.Cert
