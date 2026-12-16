module

public import Norms.Channel

@[expose] public section

/-! The two-factor matrix and the centered coordinate dilation. -/
open Matrix Finset Zhang
open scoped MatrixOrder ComplexOrder
namespace Recht.Two
noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
variable {d m K : Type*} [Fintype d] [DecidableEq d] [Fintype m] [DecidableEq m] [RCLike K]
variable {X Y P Q R : Mat d K} {k : ℕ}
variable {n : ℕ} {A : Fin n → Mat d K}

def avg (n : ℕ) := (n : ℝ)⁻¹
def rate₂ (n : ℕ) := 1 - avg n
def Z (A : Fin n → Mat d K) (i : Fin n) := A i - avg n • S A
def F₂ (A : Fin n → Mat d K) := ∑ i, ∑ j, if i = j then 0 else A i * A j
def T (A : Fin n → Mat d K) := (rate₂ n)⁻¹ • F₂ A
def B (A : Fin n → Mat d K) := S A * S A

lemma rate_pos (hn : 2 ≤ n) : 0 < rate₂ n := by
  have l : (2:ℝ) ≤ n := by exact_mod_cast hn
  unfold rate₂ avg
  rw [← one_div]
  exact sub_pos.mpr ((div_lt_one (by linarith : (0:ℝ) < n)).mpr (by linarith))

lemma centered (hn : 2 ≤ n) (A : Fin n → Mat d K) :
    ∑ i, Z A i * Z A i = ∑ i, A i * A i - avg n • B A := by
  have a : (n:ℝ) * avg n = 1 := mul_inv_cancel₀ (by exact_mod_cast (by omega : n ≠ 0))
  simp only [Z,sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,sum_sub_distrib,
    ← smul_sum,← sum_mul,← mul_sum,sum_const,card_univ,Fintype.card_fin,B]
  rw [← Nat.cast_smul_eq_nsmul ℝ,smul_smul (avg n),mul_comm (avg n),a,one_smul]
  unfold S
  simp

lemma F₂_eq (A : Fin n → Mat d K) : F₂ A = B A - ∑ i, A i * A i := by
  rw [eq_sub_iff_add_eq,F₂,B,S,sum_mul,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [mul_sum,← sum_ite_eq i (fun j => A i * A j) (s := univ) |>.trans (ite_eq_left (mem_univ i))]
  rw [← sum_add_distrib]
  exact sum_congr rfl fun j _ => by split <;> simp

lemma variance (hn : 2 ≤ n) (A : Fin n → Mat d K) :
    T A = B A - (rate₂ n)⁻¹ • ∑ i, Z A i * Z A i := by
  rw [T,F₂_eq,centered hn]
  have a := rate_pos hn
  apply_fun fun M => rate₂ n • M using smul_right_injective _ a.ne'
  simp only [smul_inv_smul₀ a.ne',smul_sub]
  rw [rate₂,sub_smul,one_smul]
  abel

lemma z_adj (ha : ∀ i, 0 ≤ A i) (i) : (Z A i)ᴴ = Z A i := by
  simp [Z,herm (ha i),sHerm ha]
lemma b_pos (ha : ∀ i, 0 ≤ A i) : 0 ≤ B A := by
  simpa [B,sHerm ha] using (posSemidef_conjTranspose_mul_self (S A)).nonneg
lemma bh (ha : ∀ i, 0 ≤ A i) : (B A).IsHermitian := (b_pos ha).posSemidef.isHermitian
lemma th (hn : 2 ≤ n) (ha : ∀ i, 0 ≤ A i) : (T A).IsHermitian := by
  rw [variance hn]
  exact show _ᴴ = _ by simp [conjTranspose_sum,z_adj ha,herm (b_pos ha)]

def colMap (A : Fin n → Mat d K) : Matrix (Fin n × d) d K :=
  Matrix.of fun p j => CFC.sqrt (A p.1) p.2 j
def coord (d K : Type*) [RCLike K] [DecidableEq d] (i : Fin n) : Mat (Fin n × d) K :=
  diagonal fun p => if p.1 = i then 1 else 0
def shift (d K : Type*) [RCLike K] [DecidableEq d] (i : Fin n) : Mat (Fin n × d) K :=
  coord d K i - avg n • (1 : Mat (Fin n × d) K)

lemma coord_mul (j i : Fin n) :
    coord d K j * coord d K i = if j = i then coord d K j else 0 := by
  unfold coord
  rw [diagonal_mul_diagonal]
  split
  · subst i; congr 1; funext p; split <;> simp
  · rw [← diagonal_zero]; congr 1; funext p; split <;> split <;> simp_all

lemma coord_sum : ∑ i : Fin n, coord d K i = 1 := by
  ext p q
  by_cases h : p = q
  · subst q; simp [Matrix.sum_apply,coord]
  · simp [Matrix.sum_apply,coord,diagonal_apply_ne _ h,one_apply_ne h]

lemma col_coord (ha : ∀ i, 0 ≤ A i) (i) :
    (colMap A)ᴴ * coord d K i * colMap A = A i := by
  have f : (CFC.sqrt (A i))ᴴ * CFC.sqrt (A i) = A i := by
    rw [herm (CFC.sqrt_nonneg _),CFC.sqrt_mul_sqrt_self _ (ha i)]
  ext j k
  refine Eq.trans ?_ (congrArg (fun M => M j k) f)
  rw [mul_apply,Fintype.sum_prod_type,sum_comm]
  simp only [coord,mul_diagonal]
  simp [colMap,ite_mul,mul_ite,mul_apply]

lemma col_gram (ha : ∀ i, 0 ≤ A i) : (colMap A)ᴴ * colMap A = S A := by
  unfold S
  simp_rw [← col_coord ha]
  rw [← Matrix.sum_mul,← Matrix.mul_sum,coord_sum,Matrix.mul_one]

lemma col_shift (ha : ∀ i, 0 ≤ A i) (i) :
    (colMap A)ᴴ * shift d K i * colMap A = Z A i := by
  simp [shift,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,
    col_gram ha,col_coord ha,Z]

lemma shifts (hn : 2 ≤ n) : Channel (shift d K (n := n)) (rate₂ n) := by
  refine ⟨rate_pos hn,fun i => ?_,?_⟩
  · have e : (coord d K i)ᴴ = coord d K i := by
      unfold coord; rw [diagonal_conjTranspose]; congr 1; funext p; simp
    simp [shift,e]
  · let A : Fin n → Mat (Fin n × d) K := coord d K
    have a : S A = 1 := coord_sum
    have e : shift d K (n := n) = Z A := by funext i; rw [Z,a]; rfl
    rw [e,centered hn,B,a,Matrix.one_mul,rate₂,sub_smul,one_smul]
    simp [A,coord_mul,coord_sum]

lemma averages (hn : 2 ≤ n) (A : Fin n → Mat d K) :
    0 < avg n * avg n ∧
    ((n:ℝ) * ((n:ℝ) - 1))⁻¹ • F₂ A = (avg n * avg n) • T A ∧
    (avg n • S A)^2 = (avg n * avg n) • B A := by
  have a : (2:ℝ) ≤ n := by exact_mod_cast hn
  have b : 0 < (n:ℝ) := by linarith
  have c : 0 < avg n := inv_pos.mpr b
  have e : ((n:ℝ) * ((n:ℝ) - 1))⁻¹ = (avg n * avg n) * (rate₂ n)⁻¹ := by
    unfold rate₂ avg
    have f : (n:ℝ) - 1 ≠ 0 := by linarith
    field_simp
  exact ⟨mul_pos c c,by rw [e,T,smul_smul],by rw [sq,smul_mul_assoc,mul_smul_comm,smul_smul,B]⟩
