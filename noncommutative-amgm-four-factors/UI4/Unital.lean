module
public import UI4.Comparison

@[expose] public section
open Matrix Finset Zhang Recht Recht.Two
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
namespace UI4
noncomputable section
set_option maxHeartbeats 1000000
variable {n k : ℕ} {d K : Type*} [Fintype d] [DecidableEq d] [RCLike K]
variable {A : Fin n → Mat d K} {P M : Mat d K}

lemma annihilate (p : Proj P) (h : 0 ≤ M) (e : tr (P * M) = 0) : M * P = 0 := by
  have g : CFC.sqrt M * P = 0 := by
    apply gram_zero
    rw [conjTranspose_mul,p.adj,herm (CFC.sqrt_nonneg _),← Matrix.mul_assoc,cyc _ P,
      ← Matrix.mul_assoc,← Matrix.mul_assoc,p.sq,Matrix.mul_assoc,CFC.sqrt_mul_sqrt_self M h]
    exact e
  rw [← CFC.sqrt_mul_sqrt_self M h,Matrix.mul_assoc,g,Matrix.mul_zero]

lemma unital_bounds (hn : 4 ≤ n) (ha : ∀ i, 0 ≤ A i) (hs : S A = 1) :
    Cert (1 - scaled A) (Common A) ∧ Cert (1 + scaled A) (fun x => x = 0) := by
  have b := normalized hn ha hs.le
  have hp := inv_pos.mpr (Recht.rate_pos hn)
  constructor
  · simpa only [scaled,smul_sub,inv_smul_smul₀ (Recht.rate_pos hn).ne'] using b.upper.scale hp
  · simpa only [scaled,smul_add,inv_smul_smul₀ (Recht.rate_pos hn).ne'] using b.lower.scale hp

theorem unital_ky (hn : 4 ≤ n) (ha : ∀ i, 0 ≤ A i) (hs : S A = 1) (k : ℕ) :
    ky (scaledHerm ha) k ≤ ky (fourthHerm ha) k := by
  obtain ⟨a,b⟩ := unital_bounds hn ha hs
  apply ky_of_sandwich
  · rw [hs,one_pow,neg_le_iff_add_nonneg,add_comm]; exact b.pos
  · rw [hs,one_pow]; exact sub_nonneg.mp a.pos

theorem unital_eq (hn : 4 ≤ n) (ha : ∀ i, 0 ≤ A i) (hs : S A = 1)
    (hk : k ≤ Fintype.card d) :
    ky (scaledHerm ha) k = ky (fourthHerm ha) k ↔ TopCommon ha k := by
  refine ⟨fun e => ?_, fun h => (unital_ky hn ha hs k).antisymm (common_lower hn ha hk h)⟩
  obtain ⟨a,b⟩ := unital_bounds hn ha hs
  obtain ⟨P,Q,p,q,o,t,u,_⟩ := select (scaledHerm ha) hk
  have w := ky_bound (fourthHerm ha) hk (p.join q o).pos (p.join q o).le (by rw [tr_add,t])
  have y : S A ^ 4 = 1 := by rw [hs,one_pow]
  have z : tr ((P+Q)*S A^4) = k := by rw [y,Matrix.mul_one,tr_add,t]
  rw [z] at w
  have l := tr_prod p.pos a.pos
  have r := tr_prod q.pos b.pos
  have le : tr (P * (1 - scaled A)) = 0 ∧ tr (Q * (1 + scaled A)) = 0 := by
    rw [mul_sub,Matrix.mul_one,tr_sub] at l ⊢
    rw [mul_add,Matrix.mul_one,tr_add] at r ⊢
    constructor <;> linarith only [l,r,w,t,u,e]
  have v := annihilate q b.pos le.2
  have zero : Q = 0 := by
    ext i j
    exact congrFun (b.kill (fun x => Q x j) (congrArg (fun B : Mat d K => fun x => B x j) v)) i
  subst Q
  have tp : tr P = k := by simpa [tr] using t
  have score : tr (P * S A ^ 4) = ky (fourthHerm ha) k := by
    simpa [tr] using z.trans (show (k : ℝ) = ky (fourthHerm ha) k by
      have r0 : tr ((0 : Mat d K) * scaled A) = 0 := by simp [tr]
      rw [mul_sub,Matrix.mul_one,tr_sub] at l
      linarith only [u,e,w,r0,tp,l])
  refine ⟨P,p,tp,by rw [hs,Matrix.mul_one,Matrix.one_mul],score,fun i => ?_⟩
  have m := annihilate p a.pos le.1
  rw [hs,Matrix.one_mul]
  ext x j
  have h := a.kill (fun x => P x j) (congrArg (fun B : Mat d K => fun x => B x j) m)
  simpa only [Matrix.mul_apply,mulVec,dotProduct,avg,one_div,Matrix.smul_apply,Pi.smul_apply] using congrFun (h i) x

theorem unital_norm (hn : 4 ≤ n) (ha : ∀ i, 0 ≤ A i) (hs : S A = 1)
    (N : Seminorm K (Mat d K))
    (hN : ∀ U V : unitaryGroup d K, ∀ X, N (U.val * X * V.val) = N X) :
    N (withoutReplacement A) ≤ N (withReplacement A) :=
  norm_of_ky hn ha (unital_ky hn ha hs) N hN


theorem unital_singular (hn : 4 ≤ n) (ha : ∀ i, 0 ≤ A i) (hs : S A = 1)
    (hk : k ≤ Fintype.card d) :
    kyFanNorm (F₄ A) k ≤ rate n * kyFanNorm (S A ^ 4) k ∧
    (kyFanNorm (F₄ A) k = rate n * kyFanNorm (S A ^ 4) k ↔ TopCommon ha k) := by
  have e : F₄ A = rate n • scaled A := (smul_inv_smul₀ (Recht.rate_pos hn).ne' _).symm
  rw [singular_eq (fourthHerm ha),e,singular_scale (scaledHerm ha) (Recht.rate_pos hn).le,
    mul_right_inj' (Recht.rate_pos hn).ne']
  exact ⟨mul_le_mul_of_nonneg_left (unital_ky hn ha hs k) (Recht.rate_pos hn).le,
    unital_eq hn ha hs hk⟩

theorem upper_sharp (hn : 4 ≤ n) (K : Type*) [RCLike K] {c : ℝ} (lt : c < rate n) :
    ∃ A : Fin n → Mat (Fin 1) K, (∀ i, 0 ≤ A i) ∧
      ¬ F₄ A ≤ (c * ‖S A‖^3) • S A := by
  let A := fun _ : Fin n => avg n • (1 : Mat (Fin 1) K)
  have hp : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have s : S A = 1 := by
    rw [S,show (∑ i, A i) = ∑ _ : Fin n, avg n • (1 : Mat (Fin 1) K) from rfl,
      sum_const,card_univ,Fintype.card_fin,← Nat.cast_smul_eq_nsmul ℝ,avg,smul_inv_smul₀ hp.ne']
  refine ⟨A,fun _ => scalePos (inv_pos.mpr hp).le PosSemidef.one.nonneg,fun bad => ?_⟩
  rw [equal_inputs hn (fun _ _ => rfl),s,one_pow,norm_one,one_pow,mul_one] at bad
  have t := tr_mono bad
  rw [tr_smul,tr_smul,Two.trace_one,Fintype.card_fin,Nat.cast_one,mul_one,mul_one] at t
  exact lt.not_ge t

end
end UI4
