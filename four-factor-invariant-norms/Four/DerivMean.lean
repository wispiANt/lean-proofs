module

public import Four.Variance
public import Four.DerivScalar
public import UI3.Base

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

def mass (n : ℕ) := (n-1 : ℝ)⁻¹
def param (n : ℕ) := (n:ℝ)/(n-2 : ℝ)
def mean (P : R) : M := mass n • ∑ i ∈ J, P i
def fixed (n : ℕ) (x : M) : Fin n → M := fun _ => x
def center (P : R) : R := P - fixed n (mean P)
def δ (P : R) := P 0 - mean P
def av (Y P Q : R) := mass n * ∑ i ∈ J, form (Y i) (P i) (Q i)
def weighted (Y P Q : R) :=
  ∑ b, ∑ a, ∑ c, coefficient a b c * form (Y b) (P a) (Q c)

lemma mass_pos (hn : 4 ≤ n) : 0 < mass n := by
  have g : (4:ℝ) ≤ n := by exact_mod_cast hn
  exact inv_pos.mpr (by linarith)

lemma mass_card (hn : 4 ≤ n) : mass n * ((J).card : ℝ) = 1 := by
  rw [count_nonzero hn,mass,inv_mul_cancel₀]
  have g : (4:ℝ) ≤ n := by exact_mod_cast hn
  linarith

lemma param_pos (hn : 4 ≤ n) : 0 < param n := by
  have g : (4:ℝ) ≤ n := by exact_mod_cast hn
  exact div_pos (by linarith) (by linarith)

lemma dir_zero (P : R) : UI4.combine (direction 0) P = δ P := by
  have e (a : Fin n) (ha : a ∈ J) : direction 0 a = -mass n := by
    simp [direction,interior,(mem_erase.mp ha).1,mass,neg_div]
  unfold UI4.combine
  rw [← sum_erase_add _ _ (mem_univ 0),
    sum_congr rfl (fun i hi => congrArg (· • P i) (e i hi)),← Finset.smul_sum,
    show direction (0:Fin n) 0 = 1 by simp [direction,interior],one_smul,neg_smul,add_comm]
  rw [← sub_eq_add_neg]; rfl

lemma dir_ne (hn : 4 ≤ n) (P : R) {b : Fin n} (hb : b ≠ 0) :
    UI4.combine (direction b) P = δ P + param n • center P b := by
  have g : (4:ℝ) ≤ n := by exact_mod_cast hn
  have h₁ : (n-1:ℝ) ≠ 0 := by linarith
  have h₂ : (n-2:ℝ) ≠ 0 := by linarith
  have e : 2/(n-2:ℝ) = mass n + param n * mass n := by
    unfold mass param; field_simp; ring
  rw [direction_sum hn P hb,e,add_smul,← smul_smul]
  simp only [δ,center,mean,Pi.sub_apply,fixed,smul_sub,param]
  abel

lemma form_symm {A : M} (h : Aᴴ = A) (P Q : M) : form A P Q = form A Q P := by
  have e : tr ((Pᴴ*A*Q)ᴴ) = tr (Pᴴ*A*Q) := by
    rw [tr,trace_conjTranspose]; exact RCLike.conj_re _
  simpa only [form,conjTranspose_mul,conjTranspose_conjTranspose,h,Matrix.mul_assoc] using e.symm

lemma form_lsub (A P Q W : M) : form A (P-Q) W = form A P W - form A Q W := by
  simp [form,Matrix.sub_mul,tr_sub]
lemma form_rsub (A P Q W : M) : form A P (Q-W) = form A P Q - form A P W := by
  simp [form,Matrix.mul_sub,tr_sub]
lemma form_msub (A B P Q : M) : form (A-B) P Q = form A P Q - form B P Q := by
  simp [form,Matrix.mul_sub,Matrix.sub_mul,tr_sub]
lemma form_madd (A B P Q : M) : form (A+B) P Q = form A P Q + form B P Q := by
  simp [form,Matrix.mul_add,Matrix.add_mul,tr_add]

lemma tr_finset {ι : Type*} (s : Finset ι) (f : ι → M) :
    tr (∑ i ∈ s, f i) = ∑ i ∈ s, tr (f i) := by simp [tr,trace_sum]

lemma form_mix {ι : Type*} (s : Finset ι) (A : M) (f g : ι → ℝ) (P Q : ι → M) :
    form A (∑ i ∈ s, f i • P i) (∑ i ∈ s, g i • Q i) =
    ∑ i ∈ s, ∑ j ∈ s, f i * g j * form A (P i) (Q j) := by
  simp only [form,conjTranspose_sum,conjTranspose_smul,star_trivial,Matrix.sum_mul]
  simp only [Matrix.mul_sum,Matrix.smul_mul,Matrix.mul_smul,tr_smul,mul_assoc,tr_finset]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_left_comm _ _ _

lemma gram_psd {A : M} (ha : 0 ≤ A) (P : ℕ → M) (k : ℕ) :
    PSD k (fun i j => form A (P i) (P j)) := by
  intro f
  rw [← form_mix]
  exact (square ha _).1

lemma av_fixed (hn : 4 ≤ n) (A P Q : M) :
    av (fixed n A) (fixed n P) (fixed n Q) = form A P Q := by
  simp only [av,fixed,sum_const,nsmul_eq_mul,← mul_assoc,mass_card hn,one_mul]

lemma av_mean (A P : M) (Q : R) :
    av (fixed n A) (fixed n P) Q = form A P (mean Q) := by
  simp only [av,fixed,form,mean,Matrix.mul_smul,Matrix.mul_sum,tr_smul,tr_finset]

lemma av_symm {Y : R} (h : ∀ i, (Y i)ᴴ = Y i) (P Q : R) :
    av Y P Q = av Y Q P := by
  unfold av
  exact congrArg _ (sum_congr rfl fun i _ => form_symm (h i) _ _)

lemma av_psd {Y : R} (hn : 4 ≤ n) (h : ∀ i, 0 ≤ Y i) (P : ℕ → R) (k : ℕ) :
    PSD k (fun i j => av Y (P i) (P j)) := by
  intro f
  have e (i j : ℕ) : f i * f j * av Y (P i) (P j) =
      mass n * ∑ b ∈ J, f i * f j * form (Y b) (P i b) (P j b) := by
    rw [av,← mul_sum,mul_left_comm]
  simp only [e,← mul_sum _ _ (mass n)]
  apply mul_nonneg (mass_pos hn).le
  conv_rhs =>
    arg 2; ext i
    rw [sum_comm]
  rw [sum_comm]
  exact sum_nonneg fun b _ => gram_psd (h b) (fun i => P i b) k f
