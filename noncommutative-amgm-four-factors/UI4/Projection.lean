module
public import UI4.Unital

@[expose] public section
open Matrix Finset Zhang Recht Recht.Two
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
namespace UI4
noncomputable section
variable {n k : ℕ} {d K : Type*} [Fintype d] [DecidableEq d] [RCLike K]
variable {A : Fin n → Mat d K}

lemma supported_sum (ha : ∀ i, 0 ≤ A i) (p : Proj (S A)) :
    S A * F₄ A * S A = F₄ A := by
  have r (i) : A i * S A = A i := by
    have h := kill ha (show S A * (1-S A) = 0 by rw [mul_sub,Matrix.mul_one,p.sq,sub_self]) i
    rw [mul_sub,Matrix.mul_one,sub_eq_zero] at h
    exact h.symm
  have l (i) : S A * A i = A i := by
    simpa only [conjTranspose_mul,p.adj,herm (ha i)] using congrArg conjTranspose (r i)
  rw [F₄,ifFour]
  simp only [mul_sum,sum_mul,Matrix.mul_assoc,r]
  simp only [← Matrix.mul_assoc,l]

theorem projection_bounds (hn : 4 ≤ n) (ha : ∀ i, 0 ≤ A i) (p : Proj (S A)) :
    -(rate n • S A) ≤ F₄ A ∧ F₄ A ≤ rate n • S A := by
  have b := normalized hn ha p.le
  have u := (b.upper.sand (S A)).pos
  have l := (b.lower.sand (S A)).pos
  rw [p.adj,mul_sub,mul_smul_comm,Matrix.mul_one,sub_mul,smul_mul_assoc,p.sq,
    supported_sum ha p] at u
  rw [p.adj,mul_add,mul_smul_comm,Matrix.mul_one,add_mul,smul_mul_assoc,p.sq,
    supported_sum ha p] at l
  exact ⟨by rw [neg_le_iff_add_nonneg,add_comm]; exact l,sub_nonneg.mp u⟩

theorem projection_ky (hn : 4 ≤ n) (ha : ∀ i, 0 ≤ A i) (p : Proj (S A)) (k : ℕ) :
    ky (scaledHerm ha) k ≤ ky (fourthHerm ha) k := by
  obtain ⟨l,u⟩ := projection_bounds hn ha p
  have e : S A ^ 4 = S A := by simp only [pow_succ,pow_zero,Matrix.one_mul,p.sq]
  have g := inv_pos.mpr (Recht.rate_pos hn)
  apply ky_of_sandwich
  · have a := scalePos g.le (sub_nonneg.mpr l)
    rw [smul_sub,smul_neg,inv_smul_smul₀ (Recht.rate_pos hn).ne',sub_nonneg] at a
    rw [e]; exact a
  · have a := scalePos g.le (sub_nonneg.mpr u)
    rw [smul_sub,inv_smul_smul₀ (Recht.rate_pos hn).ne',sub_nonneg] at a
    rw [e]; exact a

theorem projection_norm (hn : 4 ≤ n) (ha : ∀ i, 0 ≤ A i) (p : Proj (S A))
    (N : Seminorm K (Mat d K))
    (hN : ∀ U V : unitaryGroup d K, ∀ X, N (U.val * X * V.val) = N X) :
    N (withoutReplacement A) ≤ N (withReplacement A) :=
  norm_of_ky hn ha (projection_ky hn ha p) N hN

lemma top_commutes {P M : Mat d K} {k : ℕ} (p : Proj P) (m : Proj M) (t : tr P = k)
    (best : ∀ Y : Mat d K, 0 ≤ Y → Y ≤ 1 → tr Y ≤ k → tr (Y*M) ≤ tr (P*M)) :
    M * P = P * M := by
  rcases le_or_gt (tr M) (k:ℝ) with h|h
  · have g := best M m.pos m.le h
    rw [m.sq] at g
    have e := annihilate p.compl m.pos (by
      rw [sub_mul,Matrix.one_mul,tr_sub]; exact sub_eq_zero.mpr (g.antisymm (paid m.pos p.le)))
    rw [mul_sub,Matrix.mul_one,sub_eq_zero] at e
    exact e.symm.trans (by simpa only [conjTranspose_mul,m.adj,p.adj] using congrArg conjTranspose e)
  have a := lt_of_le_of_lt (Nat.cast_nonneg k) h
  let c := (k:ℝ)/tr M
  have u : c ≤ 1 := (div_le_one a).mpr h.le
  have b : c * tr M = k := div_mul_cancel₀ _ a.ne'
  have j : c • M ≤ M := by
    have x := scalePos (sub_nonneg.mpr u) m.pos
    rwa [sub_smul,one_smul,sub_nonneg] at x
  have g := best (c • M) (scalePos (div_nonneg (Nat.cast_nonneg k) a.le) m.pos)
    (j.trans m.le) (by rw [tr_smul,b])
  rw [smul_mul_assoc,m.sq,tr_smul,b] at g
  have e := annihilate p m.compl.pos (by
    have v := tr_prod p.pos m.compl.pos
    rw [mul_sub,Matrix.mul_one,tr_sub,t] at v ⊢
    exact v.antisymm' (sub_nonpos.mpr g))
  rw [sub_mul,Matrix.one_mul,sub_eq_zero] at e
  exact e.symm.trans (by simpa only [conjTranspose_mul,m.adj,p.adj] using congrArg conjTranspose e)

theorem projection_eq (hn : 4 ≤ n) (ha : ∀ i, 0 ≤ A i) (s : Proj (S A))
    {k : ℕ} (hk : k ≤ Fintype.card d) :
    ky (scaledHerm ha) k = ky (fourthHerm ha) k ↔ TopCommon ha k := by
  refine ⟨fun e => ?_,fun h => (projection_ky hn ha s k).antisymm (common_lower hn ha hk h)⟩
  have b := normalized hn ha s.le
  have hp := inv_pos.mpr (Recht.rate_pos hn)
  have u : Cert (S A - scaled A) (fun x => Common A (S A *ᵥ x)) := by
    have w := (b.upper.sand (S A)).scale hp
    rwa [s.adj,mul_sub,mul_smul_comm,Matrix.mul_one,sub_mul,smul_mul_assoc,s.sq,
      supported_sum ha s,smul_sub,inv_smul_smul₀ (Recht.rate_pos hn).ne'] at w
  have l : Cert (S A + scaled A) (fun x => S A *ᵥ x = 0) := by
    have w := (b.lower.sand (S A)).scale hp
    rwa [s.adj,mul_add,mul_smul_comm,Matrix.mul_one,add_mul,smul_mul_assoc,s.sq,
      supported_sum ha s,smul_add,inv_smul_smul₀ (Recht.rate_pos hn).ne'] at w
  obtain ⟨P,Q,p,q,o,t,y,_⟩ := select (scaledHerm ha) hk
  have z : S A^4 = S A := by simp only [pow_succ,pow_zero,Matrix.one_mul,s.sq]
  have w := ky_bound (fourthHerm ha) hk (p.join q o).pos (p.join q o).le (by rw [tr_add,t])
  have a := tr_prod p.pos u.pos
  have c := tr_prod q.pos l.pos
  have eq : tr (P * (S A - scaled A)) = 0 ∧ tr (Q * (S A + scaled A)) = 0 ∧
      tr ((P+Q)*S A^4) = ky (fourthHerm ha) k := by
    have j : tr ((P+Q)*S A^4) = tr (P*S A) + tr (Q*S A) := by rw [z,add_mul,tr_add]
    rw [j] at w ⊢
    rw [mul_sub,tr_sub] at a ⊢
    rw [mul_add,tr_add] at c ⊢
    exact ⟨by linarith,by linarith,by linarith⟩
  refine ⟨P+Q,p.join q o,by rw [tr_add,t],?_,eq.2.2,?_⟩
  · apply top_commutes (p.join q o) s (by rw [tr_add,t])
    intro Y ya yb yt
    have g := (ky_bound (fourthHerm ha) hk ya yb yt).trans_eq eq.2.2.symm
    rwa [z] at g
  have m := annihilate p u.pos eq.1
  have f := annihilate q l.pos eq.2.1
  have sq : S A * Q = 0 := by
    ext i j
    exact congrFun (l.kill (fun x => Q x j) (congrArg (fun B : Mat d K => fun x => B x j) f)) i
  intro i
  have r : A i * S A = A i := by
    have h := kill ha (show S A * (1-S A) = 0 by rw [mul_sub,Matrix.mul_one,s.sq,sub_self]) i
    rw [mul_sub,Matrix.mul_one,sub_eq_zero] at h
    exact h.symm
  rw [mul_add,mul_add,kill ha sq,sq,add_zero,add_zero,← r,Matrix.mul_assoc]
  ext x j
  have h := u.kill (fun x => P x j) (congrArg (fun B : Mat d K => fun x => B x j) m)
  simpa only [Matrix.mul_apply,mulVec,dotProduct,avg,one_div,Matrix.smul_apply,Pi.smul_apply]
    using congrFun (h i) x

theorem projection_singular (hn : 4 ≤ n) (ha : ∀ i, 0 ≤ A i) (hs : Proj (S A))
    (hk : k ≤ Fintype.card d) :
    kyFanNorm (F₄ A) k ≤ rate n * kyFanNorm (S A ^ 4) k ∧
    (kyFanNorm (F₄ A) k = rate n * kyFanNorm (S A ^ 4) k ↔ TopCommon ha k) := by
  have e : F₄ A = rate n • scaled A := (smul_inv_smul₀ (Recht.rate_pos hn).ne' _).symm
  rw [singular_eq (fourthHerm ha),e,singular_scale (scaledHerm ha) (Recht.rate_pos hn).le,
    mul_right_inj' (Recht.rate_pos hn).ne']
  exact ⟨mul_le_mul_of_nonneg_left (projection_ky hn ha hs k) (Recht.rate_pos hn).le,
    projection_eq hn ha hs hk⟩

end
end UI4
