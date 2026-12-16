module

public import FH.KyFan

@[expose] public section

noncomputable section
namespace FH
open Matrix Finset
open scoped Matrix
set_option maxHeartbeats 1000000
variable {n : Type} [Fintype n] [DecidableEq n]

/-- Decreasing singular values, from the ordered Gram eigenvalues. -/
def singular (X : Sq n) (i : ℕ) :=
  Real.sqrt (desc (isHermitian_conjTranspose_mul_self X).eigenvalues i)

def kyFanNorm (k : ℕ) (X : Sq n) := pref (min k (Fintype.card n)) (singular X)

lemma ky_square (A : PD n) {k : ℕ} (h : k ≤ Fintype.card n) :
    ky (A.raise 2) k = pref k (fun i => desc A.ev i ^ (2 : ℝ)) := by
  apply le_antisymm _ (ky_raise A 2 h)
  rw [← attain _ h]
  let U := frame (A.raise 2) h
  change score (A.pow 2) U ≤ _
  rw [PD.formula,score_diag,prefix_map A.ev h (fun x => x ^ (2 : ℝ))]
  have e : Iso A.basisᴴ := by rw [Iso,conjTranspose_conjTranspose,A.coiso]
  apply (e.mul (frame_iso _ h)).weights (size _ h)
  intro i hi j hj
  exact Real.rpow_le_rpow (A.positive j).le (best _ h i hi j hj) (by norm_num)

lemma gram_desc (A : PD n) (i : ℕ) (hi : i < Fintype.card n) :
    desc (A.raise 2).ev i = desc A.ev i ^ (2 : ℕ) := by
  have g := ky_square A (Nat.succ_le_of_lt hi)
  have e := ky_square A hi.le
  unfold ky pref at g e
  rw [sum_range_succ,sum_range_succ,e] at g
  simpa using add_left_cancel g

lemma singular_pd (A : PD n) (i : ℕ) (hi : i < Fintype.card n) :
    singular A.val i = desc A.ev i := by
  have g : A.valᴴ * A.val = (A.raise 2).val := by
    change _ = A.pow 2
    rw [← A.pow_one,PD.herm,PD.plus,show (1:ℝ)+1 = 2 by norm_num]
  have e : (isHermitian_conjTranspose_mul_self A.val).eigenvalues = (A.raise 2).ev := by
    unfold PD.ev
    congr 1
  rw [singular,e,gram_desc _ _ hi,Real.sqrt_sq (desc_pos _ A.positive i hi).le]

lemma kyFanNorm_pd (A : PD n) (k : ℕ) :
    kyFanNorm k A.val = ky A (min k (Fintype.card n)) := by
  unfold kyFanNorm ky pref
  apply sum_congr rfl
  exact fun i hi => singular_pd A i ((mem_range.mp hi).trans_le (min_le_right _ _))
end FH
