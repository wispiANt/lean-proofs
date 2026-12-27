module
public import UI4.Words
public import Norms.Singular
/-! The shared Ky Fan dominance argument adapts weighted-freewan-hayajneh and bourin-monotone-pair in wispiANt/lean-proofs. -/
@[expose] public section
open Matrix Finset Zhang Recht Recht.Two
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace UI4
noncomputable section
set_option maxHeartbeats 1000000
variable {n k : ℕ} {d K : Type*} [Fintype d] [DecidableEq d] [RCLike K]
variable {A : Fin n → Mat d K} {X Y : Mat d K}

theorem ky_of_sandwich (h : X.IsHermitian) (g : Y.IsHermitian)
    (lo : -Y ≤ X) (hi : X ≤ Y) (k : ℕ) : ky h k ≤ ky g k := by
  suffices ∀ j, j ≤ Fintype.card d → ky h j ≤ ky g j by
    simpa only [ky,fan,min_assoc,min_self] using this _ (min_le_right k (Fintype.card d))
  intro j hj
  obtain ⟨P,Q,p,q,o,t,u,_⟩ := select h hj
  have b := ky_bound g hj (p.join q o).pos (p.join q o).le (by rw [tr_add,t])
  have l := tr_prod q.pos (sub_nonneg.mpr lo)
  have r := tr_prod p.pos (sub_nonneg.mpr hi)
  rw [sub_neg_eq_add,mul_add,tr_add] at l
  rw [mul_sub,tr_sub] at r
  rw [add_mul,tr_add] at b
  linarith only [b,u,l,r]

theorem relative_norm_of_sandwich (hn : 4 ≤ n) (ha : ∀ i, 0 ≤ A i)
    (lo : -((rate n * ‖S A‖^3) • S A) ≤ F₄ A)
    (hi : F₄ A ≤ (rate n * ‖S A‖^3) • S A)
    (N : Seminorm K (Mat d K))
    (hN : ∀ U V : unitaryGroup d K, ∀ X, N (U.val * X * V.val) = N X) :
    N (F₄ A) ≤ rate n * ‖S A‖^3 * N (S A) := by
  have g := (scalePos (mul_nonneg (Recht.rate_pos hn).le (pow_nonneg (norm_nonneg (S A)) 3))
    (Spos ha)).posSemidef.isHermitian
  have b := dominance (Invariant.ofSeminorm N hN) (hermF ha) g (ky_of_sandwich (hermF ha) g lo hi)
  simpa only [RCLike.real_smul_eq_coe_smul (K := K),map_smul_eq_mul,RCLike.norm_ofReal,
    abs_of_nonneg (mul_nonneg (Recht.rate_pos hn).le (pow_nonneg (norm_nonneg (S A)) 3))]
    using b

lemma averages (hn : 4 ≤ n) (A : Fin n → Mat d K) :
    0 < avg n ^ 4 ∧ withoutReplacement A = (avg n ^ 4) • scaled A ∧
      withReplacement A = (avg n ^ 4) • (S A ^ 4) := by
  have p : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have g : 0 < avg n := inv_pos.mpr p
  refine ⟨pow_pos g _,?_,?_⟩
  · rw [withoutReplacement,scaled,smul_smul,← count_rate hn,mul_inv,
      ← mul_assoc,mul_comm _ (count n)⁻¹,mul_assoc,mul_inv_cancel₀ (pow_pos g 4).ne',mul_one]
  · simp only [withReplacement,one_div,avg,pow_succ,pow_zero,one_mul,
      smul_mul_assoc,mul_smul_comm,smul_smul,mul_assoc]

theorem norm_of_ky (hn : 4 ≤ n) (ha : ∀ i, 0 ≤ A i)
    (h : ∀ k, ky (scaledHerm ha) k ≤ ky (fourthHerm ha) k)
    (N : Seminorm K (Mat d K))
    (hN : ∀ U V : unitaryGroup d K, ∀ X, N (U.val * X * V.val) = N X) :
    N (withoutReplacement A) ≤ N (withReplacement A) := by
  obtain ⟨c,e,f⟩ := averages hn A
  have g := Invariant.ofSeminorm N hN
  rw [e,f,g.hom _ c,g.hom _ c]
  exact mul_le_mul_of_nonneg_left (dominance g _ _ h) c.le

theorem common_saturates (hn : 4 ≤ n) (ha : ∀ i, 0 ≤ A i) (hk : k ≤ Fintype.card d)
    (h : TopCommon ha k) :
    rate n * kyFanNorm (S A ^ 4) k ≤ kyFanNorm (F₄ A) k := by
  have e : F₄ A = rate n • scaled A := (smul_inv_smul₀ (Recht.rate_pos hn).ne' _).symm
  rw [singular_eq (fourthHerm ha),e,singular_scale (scaledHerm ha) (Recht.rate_pos hn).le]
  exact mul_le_mul_of_nonneg_left (common_lower hn ha hk h) (Recht.rate_pos hn).le

theorem equal_inputs (hn : 4 ≤ n) (h : ∀ i j, A i = A j) :
    F₄ A = rate n • (S A ^ 4) := by
  have g (i) : A i * (1 : Mat d K) = avg n • (S A * 1) := by
    have a : S A = (n:ℝ) • A i := by
      unfold S
      rw [sum_congr rfl (fun j _ => h j i),sum_const,card_univ,Fintype.card_fin,
        Nat.cast_smul_eq_nsmul]
    rw [a,smul_mul_assoc,avg,inv_smul_smul₀ (by exact_mod_cast (by omega : n ≠ 0))]
  have e := common_action hn (by rw [Matrix.mul_one,Matrix.one_mul]) g
  rw [Matrix.mul_one,Matrix.mul_one,scaled] at e
  rw [← e,smul_inv_smul₀ (Recht.rate_pos hn).ne']

end
end UI4
