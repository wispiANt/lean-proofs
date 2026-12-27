module

public import Four.SmallTop
public import UI4.Unital

@[expose] public section

open Matrix Finset Zhang Recht Recht.Two
open scoped MatrixOrder ComplexOrder
namespace UI4.Small
noncomputable section
set_option maxHeartbeats 1600000
variable {d K : Type*} [Fintype d] [DecidableEq d] [RCLike K]
variable {n k : ℕ} {A : Fin n → Mat d K} {P Q : Mat d K}

lemma signed_unital (hn : 4 ≤ n) (ha : ∀ i, 0 ≤ A i) (hs : S A ≤ 1)
    (p : Proj P) (q : Proj Q) (eq : tr ((P-Q)*scaled A) = tr P + tr Q) :
    Q = 0 ∧ ∀ i, A i * P = avg n • (S A * P) := by
  have bounds := Recht.normalized hn ha hs
  have hp := inv_pos.mpr (Recht.rate_pos hn)
  have a : Cert (1 - scaled A) (Common A) := by
    simpa only [scaled,smul_sub,inv_smul_smul₀ (Recht.rate_pos hn).ne'] using bounds.upper.scale hp
  have b : Cert (1 + scaled A) (fun x => x = 0) := by
    simpa only [scaled,smul_add,inv_smul_smul₀ (Recht.rate_pos hn).ne'] using bounds.lower.scale hp
  have l := tr_prod p.pos a.pos
  have r := tr_prod q.pos b.pos
  rw [Matrix.sub_mul,tr_sub] at eq
  have le : tr (P * (1 - scaled A)) = 0 ∧ tr (Q * (1 + scaled A)) = 0 := by
    rw [mul_sub,Matrix.mul_one,tr_sub] at l ⊢
    rw [mul_add,Matrix.mul_one,tr_add] at r ⊢
    constructor <;> linarith only [l,r,eq]
  have v := annihilate q b.pos le.2
  have m := annihilate p a.pos le.1
  have e (i) : A i*P = avg n • P := by
    ext x j
    have h := a.kill (fun x => P x j) (congrArg (fun B : Mat d K => fun x => B x j) m)
    simpa only [Matrix.mul_apply,mulVec,dotProduct,avg,one_div,Matrix.smul_apply,Pi.smul_apply]
      using congrFun (h i) x
  have sp : S A * P = P := by
    have g : (n:ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    simp only [S,Matrix.sum_mul,e,sum_const,card_univ,Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ,avg,smul_inv_smul₀ g]
  refine ⟨?_,fun i => by rw [e,sp]⟩
  ext i j
  exact congrFun (b.kill (fun x => Q x j) (congrArg (fun B : Mat d K => fun x => B x j) v)) i

lemma signed_radius (hn : 4 ≤ n) (ha : ∀ i, 0 ≤ A i) {t : ℝ} (ht : 0 < t)
    (hs : S A ≤ t • (1 : Mat d K)) (p : Proj P) (q : Proj Q)
    (eq : tr ((P-Q)*scaled A) = (tr P + tr Q)*t^4) :
    Q = 0 ∧ ∀ i, A i * P = avg n • (S A * P) := by
  let Y := fun i => t⁻¹ • A i
  have sy : S Y = t⁻¹ • S A := by simp only [Y,S,Finset.smul_sum]
  have hy : S Y ≤ 1 := by
    have g := scalePos (inv_pos.mpr ht).le (sub_nonneg.mpr hs)
    rwa [smul_sub,inv_smul_smul₀ ht.ne',← sy,sub_nonneg] at g
  have y : scaled Y = (t^4)⁻¹ • scaled A := by
    unfold scaled Y
    rw [F_scale,inv_pow,smul_comm]
  have e : tr ((P-Q)*scaled Y) = tr P + tr Q := by
    rw [y,Matrix.mul_smul,tr_smul,eq,mul_left_comm,inv_mul_cancel₀ (pow_pos ht 4).ne',mul_one]
  obtain ⟨a,b⟩ := signed_unital hn (A := Y) (fun i => scalePos (inv_pos.mpr ht).le (ha i)) hy p q e
  refine ⟨a,fun i => ?_⟩
  have g := b i
  unfold Y at g
  rw [show S (fun i => t⁻¹ • A i) = _ from sy,Matrix.smul_mul,Matrix.smul_mul,smul_comm (avg n)] at g
  exact smul_right_injective _ (inv_ne_zero ht.ne') g

lemma residual_action (ha : ∀ i, 0 ≤ A i) (i : Fin n) {H : Mat d K}
    (high : A i * H = avg n • (S A * H))
    {R : Mat d K} (sym : Rᴴ = R) (eq : H * R - H = R - 1) :
    R * A i * R - avg n • (R * S A * R) = A i - avg n • S A := by
  let Z := A i - avg n • S A
  have h : Z * H = 0 := by unfold Z; rw [Matrix.sub_mul,Matrix.smul_mul,high,sub_self]
  have z : Zᴴ = Z := by simp [Z,herm (ha i),sHerm ha]
  have f : Z * R = Z := by
    have t := congrArg (Z * ·) eq
    rw [Matrix.mul_sub,← Matrix.mul_assoc,h,Matrix.zero_mul,sub_self,
      Matrix.mul_sub,Matrix.mul_one] at t
    exact sub_eq_zero.mp t.symm
  have g : R * Z = Z := by simpa [z,sym] using congrArg conjTranspose f
  have w : R * Z * R = Z := by rw [g,f]
  simpa only [Z,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul] using w

lemma large_top (hn : 4 ≤ n) (ha : ∀ i, 0 ≤ A i) (hk : k ≤ Fintype.card d)
    (p : Proj P) (q : Proj Q) (o : P*Q=0) (et : tr P + tr Q = k)
    (eq : tr ((P-Q)*scaled A) = ky (fourthHerm ha) k)
    (U : unitaryGroup d K) (x : d → ℝ) (hx : ∀ i, 0 ≤ x i) (s : S A = spec U x)
    {t : ℝ} (ht : 0 ≤ t)
    (high : ∀ i, A i * spec U (fun j => if t < x j then 1 else 0) =
      avg n • (S A * spec U (fun j => if t < x j then 1 else 0)))
    (base : 0 < t → ∃ f : d → ℝ, (∀ j, x j ≤ t → f j = 1) ∧
      let R := spec U f
      S (fun i => R*A i*R) ≤ t • (1 : Mat d K) ∧
      tr ((P-Q)*scaled (fun i => R*A i*R)) = k*t^4) :
    TopCommon ha k := by
  apply attain_common hn ha hk p q o et eq
  let H := spec U (fun j => if t < x j then 1 else 0)
  rcases ht.eq_or_lt with h|h
  · right
    have e : S A * H = S A := by
      unfold H
      rw [s,spec_mul]
      congr 1; funext j
      split
      · simp
      · rename_i g; simp [le_antisymm ((le_of_not_gt g).trans h.ge) (hx j)]
    have z : S A * (1-H) = 0 := by rw [Matrix.mul_sub,e,Matrix.mul_one,sub_self]
    intro i
    have d := kill ha z i
    rw [Matrix.mul_sub,Matrix.mul_one,sub_eq_zero] at d
    rw [d,show A i * H = _ from high i,e]
  · left
    obtain ⟨f,hf,b,c⟩ := base h
    let R := spec U f
    let Y := fun i => R*A i*R
    have a : Rᴴ = R := spec_adj ..
    have r : ∀ i, 0 ≤ Y i := fun i => by
      simpa only [Y,a] using ((ha i).posSemidef.conjTranspose_mul_mul_same R).nonneg
    obtain ⟨v,w⟩ := signed_radius hn r h b p q (by rw [et]; exact c)
    refine ⟨by rw [v,Matrix.mul_zero],fun i => ?_⟩
    have l : H * R - H = R - 1 := by
      unfold H R
      rw [spec_mul,Three.spec_sub,← one_smul ℝ (1 : Mat d K),← Three.spec_const U,Three.spec_sub]
      congr 1; funext j
      split
      · simp
      · rename_i g; simp [hf j (le_of_not_gt g)]
    have y : S Y = R * S A * R := by simp only [Y,S,Matrix.mul_sum,Matrix.sum_mul]
    have m : (Y i - avg n • S Y) * P = 0 := by
      rw [Matrix.sub_mul,Matrix.smul_mul,w,sub_self]
    rw [y,show Y i = R * A i * R from rfl,
      residual_action ha i (H := H) (high i) a l,
      Matrix.sub_mul,Matrix.smul_mul,sub_eq_zero] at m
    exact m

end
end UI4.Small
