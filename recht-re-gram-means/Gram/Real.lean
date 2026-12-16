module

public import Gram.Model
public import Gram.Check

@[expose] public section

open Matrix Finset
open scoped MatrixOrder Matrix.Norms.L2Operator
noncomputable section
namespace Six
set_option maxHeartbeats 2000000
abbrev M := Gram.Mat 16

def liftZ (X : ZMat) : M := Matrix.of fun i j => (X i j : ℝ)

lemma lift_mul (X Y : ZMat) : liftZ (mul X Y) = liftZ X * liftZ Y := by
  ext i j
  simp only [liftZ, of_apply, Matrix.mul_apply, mul, Int.cast_add, Int.cast_mul,
    Fin.sum_univ_succ, Finset.univ_eq_empty, sum_empty, add_zero, add_assoc]
  rfl

lemma lift_diag (v : Ix → Int) : liftZ (diag v) = diagonal (fun i => (v i : ℝ)) := by
  ext i j
  simp [liftZ, diag, diagonal_apply]

def S : M := diagonal fun i => Real.sqrt (weight i)
def T : M := diagonal fun i => (Real.sqrt (weight i))⁻¹
lemma wp (i : Ix) : (0 : ℝ) < weight i := by exact_mod_cast weights i
lemma ST : S * T = 1 := by
  unfold S T
  rw [diagonal_mul_diagonal]
  simp [mul_inv_cancel₀ (Real.sqrt_pos.mpr (wp _)).ne']
lemma TS : T * S = 1 := by
  unfold S T
  rw [diagonal_mul_diagonal]
  simp [inv_mul_cancel₀ (Real.sqrt_pos.mpr (wp _)).ne']

def changeBasis (X : ZMat) := S * liftZ X * T
def A (l : Fin 6) := changeBasis (input l)

lemma weighted (l : Fin 6) : (S * S * liftZ (input l)).PosSemidef := by
  let Q := liftZ (factor l)
  let D : M := diagonal fun i => (coeff l i : ℝ)
  have hd : D.PosSemidef := posSemidef_diagonal_iff.mpr fun i => by
    exact_mod_cast coefficients l i
  have he : S * S * liftZ (input l) = Qᴴ * D * Q := by
    unfold S
    rw [diagonal_mul_diagonal]
    have h := congrArg liftZ (funext fun i => funext (positiveFactor l i))
    rw [lift_mul] at h
    convert h using 1
    · ext i j
      simp [diagonal_mul, liftZ, Real.mul_self_sqrt (wp _).le]
    · rw [Matrix.mul_assoc]
      congr 1
      · ext i j
        simp [D, Q, diagonal_mul, liftZ]
  rw [he]
  exact hd.conjTranspose_mul_mul_same Q

theorem psd (l : Fin 6) : (A l).PosSemidef := by
  have h := (weighted l).conjTranspose_mul_mul_same T
  have ht : Tᴴ = T := by simp [T]
  rw [ht, ← Matrix.mul_assoc, ← Matrix.mul_assoc, TS, one_mul] at h
  exact h

lemma change_mul (X Y : ZMat) :
    changeBasis (mul X Y) = changeBasis X * changeBasis Y := by
  simp only [changeBasis, lift_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc T S, TS, one_mul]

lemma change_diag (v : Ix → Int) :
    changeBasis (diag v) = diagonal (fun i => (v i : ℝ)) := by
  unfold changeBasis S T
  rw [lift_diag, diagonal_mul_diagonal, diagonal_mul_diagonal]
  congr 1
  funext i
  rw [mul_comm _ (v i : ℝ), mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr (wp i)).ne', mul_one]

lemma change_total (f : Fin 6 → ZMat) :
    changeBasis (total f) = ∑ i, changeBasis (f i) := by
  have ha (X Y : ZMat) : changeBasis (add X Y) = changeBasis X + changeBasis Y := by
    have e : liftZ (add X Y) = liftZ X + liftZ Y := by ext; simp [liftZ, add]
    simp only [changeBasis, e, Matrix.mul_add, Matrix.add_mul]
  simp only [total, ha, Fin.sum_univ_succ, Finset.univ_eq_empty, sum_empty, add_zero]
  rfl

def labels (b : ℕ) := univ.filter fun i : Fin 6 => b.testBit i.val

set_option maxHeartbeats 0 in
lemma bits : ∀ b : Fin 64, ∀ i j : Fin 6, b.val.testBit i.val = true →
    ((b.val - 2^i.val).testBit j.val = true ↔ j ≠ i ∧ b.val.testBit j.val = true) := by
  decide +kernel

lemma bridge (r : Bool) (m b : ℕ) (hb : b < 64) :
    changeBasis (draws r m b) = Gram.gramSum A r m (labels b) := by
  induction m generalizing b with
  | zero => simp [draws, unit, change_diag, Gram.gramSum]
  | succ m ih =>
    rw [draws, change_total, Gram.gramSum]
    unfold labels
    rw [sum_filter]
    apply sum_congr rfl
    intro i _
    split
    next h =>
      rw [sandwich, change_mul, change_mul, (psd i).isHermitian.eq,
        ih _ (by split; exact hb; exact lt_of_le_of_lt (Nat.sub_le _ _) hb)]
      change A i * _ * A i = _
      have e : labels (if r then b else b - 2^i.val) =
          (if r then labels b else (labels b).erase i) := by
        split
        · rfl
        ext j
        simpa [labels] using bits ⟨b,hb⟩ i j h
      rw [e]
      rfl
    next =>
      have e : liftZ zero = 0 := by ext; simp [liftZ, zero]
      simp [changeBasis, e]

end Six
