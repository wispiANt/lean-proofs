module

public import Four.SmallCommon
public import UI3.Subspace

@[expose] public section

open Matrix Finset Zhang Recht Recht.Two
open scoped MatrixOrder ComplexOrder
namespace UI4.Small
noncomputable section
set_option maxHeartbeats 1800000
variable {d K : Type*} [Fintype d] [DecidableEq d] [RCLike K]
variable {P Q E : Mat d K} {n k : ℕ} {A : Fin n → Mat d K}

lemma maximum_commutes (ha : ∀ i, 0 ≤ A i) (hk : k ≤ Fintype.card d)
    (e : Proj E) (et : tr E = k) (eq : tr (E*S A^4) = ky (fourthHerm ha) k) :
    S A * E = E * S A := by
  by_cases z : k = 0
  · rw [tr_zero e.pos (by simpa [z] using et),Matrix.mul_zero,Matrix.zero_mul]
  let h := (Spos ha).posSemidef
  let x := h.isHermitian.eigenvalues
  let U := h.isHermitian.eigenvectorUnitary
  let y := fun i => x i ^ 4
  have s : S A = spec U x := spectral _
  have f : S A^4 = spec U y := by
    rw [s]
    simp only [y,pow_succ,pow_zero,one_mul,spec_mul]
  have b := spec_fan U (f := y) (fun i => pow_nonneg (h.eigenvalues_nonneg i) 4)
    1 zero_le_one (f.trans (one_smul ℝ _).symm) (fourthPos ha) hk
  have sz : (tops y hk).card = k := size y hk
  obtain ⟨i,hi,lo⟩ := exists_min_image (tops y hk) y (card_pos.mp (sz.symm ▸ Nat.pos_of_ne_zero z))
  have c := fan_cutoff y hk (t := y i) lo (fun j hj => best y hk i hi j hj)
  rw [b,one_mul,c,f,← et,mul_comm (tr E)] at eq
  obtain ⟨u,v⟩ := (Three.threshold e U y (y i)).2.mp eq
  obtain ⟨cl,l,r⟩ := Three.make_clip U x h.eigenvalues_nonneg (h.eigenvalues_nonneg i)
  have a : E * cl.L = 0 := by
    have m : spec U (fun j => if y j < y i then 1 else 0) * cl.L = cl.L := by
      rw [l,spec_mul]
      congr 1; funext j
      split
      · simp
      · rename_i g
        have t : x i ≤ x j := le_of_not_gt (fun k =>
          g (pow_lt_pow_left₀ k (h.eigenvalues_nonneg _) (by decide : 4 ≠ 0)))
        simpa [Three.low] using t
    rw [← m,← Matrix.mul_assoc,u,Matrix.zero_mul]
  have g : E * cl.H = cl.H := by
    have m : spec U (fun j => if y i < y j then 1 else 0) * cl.H = cl.H := by
      rw [r,spec_mul]
      congr 1; funext j
      split
      · simp
      · rename_i g
        have t : x j ≤ x i := le_of_not_gt (fun k =>
          g (pow_lt_pow_left₀ k (h.eigenvalues_nonneg _) (by decide : 4 ≠ 0)))
        simpa [Three.high] using t
    have j : (1-E)*cl.H = 0 := by rw [← m,← Matrix.mul_assoc,v,Matrix.zero_mul]
    rw [Matrix.sub_mul,Matrix.one_mul,sub_eq_zero] at j
    exact j.symm
  have a' : cl.L * E = 0 := by simpa [e.adj,herm cl.lp] using congrArg conjTranspose a
  have g' : cl.H * E = cl.H := by simpa [e.adj,herm cl.hp] using congrArg conjTranspose g
  rw [s,cl.split,Matrix.add_mul,Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,
    Matrix.mul_add,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,a,g,a',g']

lemma attain_common (hn : 4 ≤ n) (ha : ∀ i, 0 ≤ A i) (hk : k ≤ Fintype.card d)
    (p : Proj P) (q : Proj Q) (o : P*Q = 0) (et : tr P + tr Q = k)
    (eq : tr ((P-Q)*scaled A) = ky (fourthHerm ha) k)
    (h : (S A * Q = 0 ∧ ∀ i, A i*P = avg n • (S A*P)) ∨
      (∀ i, A i = avg n • S A)) : TopCommon ha k := by
  have a : ∀ i, A i*(P+Q) = avg n • (S A*(P+Q)) := by
    intro i
    rcases h with ⟨z,e⟩|e
    · rw [Matrix.mul_add,e,kill ha z,Matrix.mul_add,z,add_zero,add_zero]
    · rw [e,Matrix.smul_mul]
  have qz : 0 ≤ tr (Q * scaled A) := by
    rcases h with ⟨z,_⟩|e
    · have t : scaled A * Q = 0 := by
        simp only [scaled,F₄,Matrix.smul_mul,Matrix.sum_mul,ite_mul,Matrix.zero_mul,
          Matrix.mul_assoc _ _ Q,kill ha z,Matrix.mul_zero,ite_self,sum_const_zero,smul_zero]
      rw [cyc,t]
      simp [tr]
    · have t := common_action hn (P := (1 : Mat d K)) (by simp)
        (A := A) (fun i => by simpa using e i)
      rw [Matrix.mul_one,Matrix.mul_one] at t
      rw [t]
      exact tr_prod q.pos (fourthPos ha)
  have r := p.join q o
  have t : tr (P+Q) = k := by rw [tr_add,et]
  have z : tr ((P+Q)*S A^4) = ky (fourthHerm ha) k := by
    refine le_antisymm (ky_bound _ hk r.pos r.le t.le)
      (le_trans ?_ (common_score_le hn ha r a))
    rw [← eq,Matrix.add_mul,Matrix.sub_mul,tr_add,tr_sub]
    linarith only [qz]
  exact ⟨P+Q,r,t,maximum_commutes ha hk r t z,z,a⟩

end
end UI4.Small
