module

public import Four.DerivMean

@[expose] public section
open Finset Matrix Zhang Recht Recht.Two
open Recht.Three (form square)
open scoped MatrixOrder ComplexOrder
namespace UI4.Deriv
noncomputable section
variable {n : ℕ} [NeZero n] {d K : Type*} [Fintype d] [DecidableEq d] [RCLike K]
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
local notation "M" => Mat d K
local notation "R" => Fin n → M
local notation "J" => (univ.erase (0 : Fin n))

def res (Y P Q : R) : ℝ :=
  (param n ^ 2)⁻¹ * (∑ b, ∑ a, ∑ c, remainder a b c * form (Y b) (P a) (Q c))

lemma res_sum (hn : 4 ≤ n) (Y P Q : R) :
    res Y P Q = (param n ^ 2)⁻¹ * ∑ b, ∑ i,
      form (Y b)
        (UI4.combine ((CFC.sqrt (Matrix.of fun a c => remainder a b c)) i) P)
        (UI4.combine ((CFC.sqrt (Matrix.of fun a c => remainder a b c)) i) Q) := by
  unfold res
  congr 1
  refine sum_congr rfl fun b _ => ?_
  let A := Matrix.of fun a c => remainder a b c
  let W := CFC.sqrt A
  have w : Wᴴ * W = A := by
    rw [herm (CFC.sqrt_nonneg A),CFC.sqrt_mul_sqrt_self _ (remainder_psd hn b).nonneg]
  have e (a c : Fin n) : remainder a b c = ∑ i, W i a * W i c := by
    simpa only [mul_apply,conjTranspose_apply,star_trivial,A,of_apply]
      using (congrArg (fun X => X a c) w).symm
  simp only [UI4.combine,form_mix]
  conv_lhs => simp only [e,sum_mul]
  conv_lhs =>
    arg 2; ext a
    rw [sum_comm]
  rw [sum_comm]

lemma res_symm (hn : 4 ≤ n) {Y : R} (h : ∀ i, (Y i)ᴴ = Y i) (P Q : R) :
    res Y P Q = res Y Q P := by
  rw [res_sum hn,res_sum hn]
  congr 1
  exact sum_congr rfl fun b _ => sum_congr rfl fun _ _ => form_symm (h b) _ _

lemma res_psd (hn : 4 ≤ n) {Y : R} (h : ∀ i, 0 ≤ Y i) (P : ℕ → R) (k : ℕ) :
    PSD k (fun i j => res Y (P i) (P j)) := by
  let Z := fun (b i : Fin n) (j : ℕ) =>
    UI4.combine ((CFC.sqrt (Matrix.of fun a c => remainder a b c)) i) (P j)
  intro f
  have e (i j : ℕ) : f i * f j * res Y (P i) (P j) =
      (param n ^ 2)⁻¹ * ∑ b, ∑ t, f i * f j * form (Y b) (Z b t i) (Z b t j) := by
    rw [res_sum hn,mul_left_comm]
    simp only [Z,mul_sum]
  simp only [e,← mul_sum _ _ ((param n ^ 2)⁻¹)]
  apply mul_nonneg (by positivity)
  conv_rhs =>
    arg 2; ext i
    rw [sum_comm]
    arg 2; ext b
    rw [sum_comm]
  rw [sum_comm]
  apply sum_nonneg
  intro b _
  rw [sum_comm]
  exact sum_nonneg fun i _ => gram_psd (h b) (Z b i) k f

lemma av_add (Y Z P Q : R) : av (Y+Z) P Q = av Y P Q + av Z P Q := by
  simp [av,form_madd,sum_add_distrib,mul_add]
lemma av_sub (Y Z P Q : R) : av (Y-Z) P Q = av Y P Q - av Z P Q := by
  simp [av,form_msub,sum_sub_distrib,mul_sub]
lemma res_add (Y Z P Q : R) : res (Y+Z) P Q = res Y P Q + res Z P Q := by
  simp [res,form_madd,sum_add_distrib,mul_add]
lemma res_sub (Y Z P Q : R) : res (Y-Z) P Q = res Y P Q - res Z P Q := by
  simp [res,form_msub,sum_sub_distrib,mul_sub]

lemma weighted_decomp (hn : 4 ≤ n) (Y P Q : R) :
    weighted Y P Q =
    form (Y 0) (δ P) (δ Q) -
    av Y (fixed n (δ P) + param n • center P) (fixed n (δ Q) + param n • center Q) +
    param n ^ 2 * res Y P Q := by
  let L := fun b => form (Y b) (UI4.combine (direction b) P) (UI4.combine (direction b) Q)
  have r : weighted Y P Q = (∑ b, signWeight b * L b) + param n ^ 2 * res Y P Q := by
    simp only [res,mul_inv_cancel_left₀ (pow_pos (param_pos hn) 2).ne',
      weighted,coefficient,L,UI4.combine,form_mix,add_mul,sum_add_distrib,mul_sum,mul_assoc]
  rw [r,← sum_erase_add _ _ (mem_univ 0),add_comm _ (signWeight 0 * L 0)]
  have e (b : Fin n) (hb : b ∈ J) :
      signWeight b * L b = -(mass n * form (Y b) (δ P + param n • center P b)
        (δ Q + param n • center Q b)) := by
    have z := (mem_erase.mp hb).1
    simp only [L,dir_ne hn P z,dir_ne hn Q z,signWeight,ite_eq_right z,neg_div,
      one_div,neg_mul,mass]
  rw [sum_congr rfl e,sum_neg_distrib,← mul_sum]
  simp only [L,dir_zero,signWeight,ite_true,one_mul,av,fixed,Pi.add_apply,
    Pi.smul_apply,sub_eq_add_neg]

lemma av_cross (Y P Q S T : R) (z : ℝ) :
    av Y (P+z • S) (Q+z • T) = av Y P Q + (av Y P T + av Y S Q)*z + av Y S T*z^2 := by
  have e (i : Fin n) : form (Y i) (P i + z • S i) (Q i + z • T i) =
      form (Y i) (P i) (Q i) + (form (Y i) (P i) (T i) + form (Y i) (S i) (Q i))*z +
      form (Y i) (S i) (T i)*z^2 := by
    simp only [form,conjTranspose_add,conjTranspose_smul,star_trivial,Matrix.add_mul,
      Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,tr_smul,tr_add]
    ring
  simp only [av,Pi.add_apply,Pi.smul_apply,e,sum_add_distrib,← sum_mul]
  ring

lemma av_lsub (Y P Q W : R) : av Y (P-Q) W = av Y P W - av Y Q W := by
  simp only [av,Pi.sub_apply,form_lsub,sum_sub_distrib,mul_sub]
lemma av_rsub (Y P Q W : R) : av Y P (Q-W) = av Y P Q - av Y P W := by
  simp only [av,Pi.sub_apply,form_rsub,sum_sub_distrib,mul_sub]

lemma centered (hn : 4 ≤ n) (P : M) (Q : R) :
    av (fixed n 1) (fixed n P) (center Q) = 0 := by
  rw [center,av_rsub,av_fixed hn,av_mean,sub_self]

lemma res_one (hn : 4 ≤ n) (P Q : R) :
    res (fixed n 1) P Q = av (fixed n 1) (center P) (center Q) := by
  have e : weighted (fixed n 1) P Q = 0 := by
    simp only [weighted,fixed]
    rw [sum_comm]
    refine sum_eq_zero fun i _ => ?_
    rw [sum_comm]
    simp only [← sum_mul,cancellation hn,zero_mul,sum_const_zero]
  rw [weighted_decomp hn,av_cross,av_fixed hn,centered hn,
    av_symm (Y := fixed n 1) (fun _ => by simp [fixed]) (center P),centered hn] at e
  apply mul_left_cancel₀ (pow_pos (param_pos hn) 2).ne'
  rw [show fixed n (1 : M) 0 = 1 from rfl] at e
  linarith only [e]
