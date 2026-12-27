module

public import Four.SmallGoal

@[expose] public section

open Matrix Finset Zhang Recht Recht.Two
open scoped MatrixOrder ComplexOrder
namespace UI4.Small
noncomputable section
set_option maxHeartbeats 1900000
variable {d K : Type*} [Fintype d] [DecidableEq d] [RCLike K]
variable {P Q E : Mat d K} {n k : ℕ} {A : Fin n → Mat d K}

/-- Common action removes the first and last letters of the compressed word.
No commutation with S is assumed. -/
lemma compress_common (hn : 4 ≤ n) (ha : ∀ i, 0 ≤ A i) (p : Proj P)
    (h : ∀ i, A i * P = avg n • (S A * P)) :
    P * scaled A * P = (S A * P)ᴴ * Two.T A * (S A * P) := by
  let M := S A * P
  have e (i) : P * A i = avg n • Mᴴ := by
    simpa [M,p.adj,herm (ha i)] using congrArg conjTranspose (h i)
  let a := ((n:ℝ)-2)*((n:ℝ)-3)*(avg n * avg n)
  have w (i j k l : Fin n) :
      P * (A i * A j * A k * A l) * P =
        (avg n * avg n) • (Mᴴ * (A j * A k) * M) := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.mul_assoc,e,Matrix.mul_assoc _ (A l),h]
    simp only [M,Matrix.smul_mul,Matrix.mul_smul,smul_smul,Matrix.mul_assoc]
  have f : P * F₄ A * P = a • (Mᴴ * Two.F₂ A * M) := by
    have er (j : Fin n) : (rest j).card = n-1 := by simp [rest]
    have ec (j k : Fin n) (hk : k ∈ rest j) : (both j k).card = n-2 := by
      rw [both,card_erase_of_mem hk,er]; omega
    rw [F₄,ifFour,show Two.F₂ A = ∑ j, ∑ k ∈ rest j, A j * A k by
      rw [sum_two,Two.F₂_eq]; rfl]
    simp only [Matrix.mul_sum,Matrix.sum_mul,w,Finset.smul_sum]
    refine sum_congr rfl fun j _ => sum_congr rfl fun k hk => ?_
    have card (i) (hi : i ∈ both j k) : ((both j k).erase i).card = n-3 := by
      rw [card_erase_of_mem hi,ec j k hk]; omega
    simp only [sum_const]
    rw [sum_congr rfl (fun i hi => by rw [card i hi]),sum_const,ec j k hk]
    simp only [← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_sub (by omega : 2 ≤ n),
      Nat.cast_sub (by omega : 3 ≤ n),Nat.cast_ofNat,smul_smul,a,mul_assoc]
  have r : (rate n)⁻¹ * a = (rate₂ n)⁻¹ := by
    have g : (4:ℝ) ≤ n := by exact_mod_cast hn
    have r2 : (n:ℝ)-2 ≠ 0 := by linarith
    have r3 : (n:ℝ)-3 ≠ 0 := by linarith
    have r0 : (n:ℝ) ≠ 0 := by linarith
    have r1 : (n:ℝ)-1 ≠ 0 := by linarith
    unfold a rate rate₂ avg
    field_simp
  rw [scaled,Matrix.mul_smul,Matrix.smul_mul,f,smul_smul,r,Two.T,Matrix.mul_smul,Matrix.smul_mul]

lemma common_score_le (hn : 4 ≤ n) (ha : ∀ i, 0 ≤ A i) (p : Proj P)
    (h : ∀ i, A i * P = avg n • (S A * P)) :
    tr (P * scaled A) ≤ tr (P * S A^4) := by
  have a : Two.T A ≤ B A := by
    rw [Two.variance (by omega)]
    refine sub_le_self _ (scalePos (inv_nonneg.mpr (Two.rate_pos (by omega)).le)
      (sum_nonneg fun i _ => ?_))
    simpa only [z_adj ha] using (posSemidef_conjTranspose_mul_self (Two.Z A i)).nonneg
  have b := ((sub_nonneg.mpr a).posSemidef.conjTranspose_mul_mul_same (S A*P)).nonneg
  rw [Matrix.mul_sub,Matrix.sub_mul,← compress_common hn ha p h] at b
  have u := tr_mono (sub_nonneg.mp b)
  have e : (S A * P)ᴴ * B A * (S A * P) = P * S A^4 * P := by
    simp only [conjTranspose_mul,p.adj,sHerm ha,Two.B,pow_succ,pow_zero,one_mul,Matrix.mul_assoc]
  rwa [e,cyc _ P,← Matrix.mul_assoc,p.sq,cyc _ P,← Matrix.mul_assoc,p.sq] at u

end
end UI4.Small
