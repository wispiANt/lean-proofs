module
public import UI4.Words
public import Norms.Sharp

@[expose] public section
open Matrix Finset Zhang Recht Recht.Two
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
namespace UI4
noncomputable section
set_option maxHeartbeats 1200000
variable {n : ℕ} {d K : Type*} [Fintype d] [DecidableEq d] [RCLike K]

lemma model (hn : 4 ≤ n) {Q : Mat d K} (q : Proj Q)
    (E : Fin n → Mat d K) (p : ∀ i, Proj (E i)) (u : ∑ i, E i = 1)
    (o : ∀ i j, i ≠ j → E i * E j = 0) (v : ∀ i, Q * E i * Q = avg n • Q)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ A : Fin n → Mat d K, (∀ i, 0 ≤ A i) ∧ S A = 1 - (1-δ) • Q ∧
      Q * F₄ A * Q = (-(rate n)*(1-δ)^3*δ) • Q := by
  let r := Real.sqrt δ
  let H := (1 : Mat d K) + (r-1) • Q
  have a : Hᴴ = H := by simp [H,q.adj]
  have b : H * H = 1 - (1-δ) • Q := by
    have z : r*r = δ := by rw [← sq]; exact Real.sq_sqrt hδ.le
    simp only [H,add_mul,mul_add,mul_smul_comm,smul_mul_assoc,Matrix.one_mul,Matrix.mul_one,q.sq]
    match_scalars <;> nlinarith only [z]
  have left : Q * H = r • Q := by
    unfold H
    rw [mul_add,mul_smul_comm,Matrix.mul_one,q.sq]
    module
  have right : H * Q = r • Q := by
    simpa only [conjTranspose_mul,a,q.adj,conjTranspose_smul,star_trivial] using
      congrArg conjTranspose left
  let A := fun i => H * E i * H
  have ha (i) : 0 ≤ A i := by
    simpa only [a] using ((p i).pos.posSemidef.conjTranspose_mul_mul_same H).nonneg
  refine ⟨A,ha,?_,?_⟩
  · unfold S A
    rw [← sum_mul,← mul_sum,u,Matrix.mul_one,b]
  let t := -(1-δ)*avg n
  have start (i) : Q * A i = r • (Q * E i * H) := by
    unfold A
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,left,smul_mul_assoc,smul_mul_assoc]
  have step (i j) (ne : i ≠ j) : Q * E i * H * A j = t • (Q * E j * H) := by
    unfold A
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ H H,b,mul_sub,
      Matrix.mul_one,mul_smul_comm,v,sub_mul,Matrix.mul_assoc Q (E i),o i j ne,
      Matrix.mul_zero,zero_sub,neg_mul,smul_mul_assoc,smul_mul_assoc,smul_mul_assoc,smul_mul_assoc]
    unfold t
    module
  have e : Q * F₄ A * Q = count n • ((r*t^3*r*avg n) • Q) := by
    apply compress_words hn
    intro i j k l ij jk kl
    rw [← Matrix.mul_assoc Q,← Matrix.mul_assoc Q,← Matrix.mul_assoc Q,start]
    simp only [smul_mul_assoc,step i j ij,step j k jk,step k l kl]
    rw [Matrix.mul_assoc _ H Q,right,mul_smul_comm,v]
    module
  rw [e,smul_smul,← count_rate hn]
  congr 1
  calc
    _ = -(count n * avg n ^ 4)*(1-δ)^3*r^2 := by unfold t; ring
    _ = _ := by rw [show r^2 = δ from Real.sq_sqrt hδ.le]

lemma flat (hn : 4 ≤ n) (K : Type*) [RCLike K] :
    ∃ Q : Mat (Fin n × Fin 1) K, Proj Q ∧ tr Q = 1 ∧
      ∀ i : Fin n, Q * coord (Fin 1) K i * Q = avg n • Q := by
  have a : (n:ℝ) * avg n = 1 := mul_inv_cancel₀ (by exact_mod_cast (by omega : n ≠ 0))
  have b : (n:K) * (avg n : K) = 1 := by
    simpa using congrArg (RCLike.ofReal (K := K)) a
  refine ⟨uniform n 1 K,⟨?_,?_⟩,?_,?_⟩
  · ext ⟨j,x⟩ ⟨l,y⟩; simp [uniform,Subsingleton.elim x y]
  · ext ⟨j,x⟩ ⟨l,y⟩
    simp [mul_apply,uniform,Fintype.sum_prod_type,← mul_assoc,b,Subsingleton.elim x (0 : Fin 1),Subsingleton.elim y (0 : Fin 1)]
  · simp [tr,trace,uniform,a]
  · intro i
    ext ⟨j,x⟩ ⟨l,y⟩
    simp [coord,Matrix.mul_apply,diagonal_apply,uniform,Fintype.sum_prod_type,
      RCLike.real_smul_eq_coe_mul,Subsingleton.elim x (0 : Fin 1),Subsingleton.elim y (0 : Fin 1)]

lemma contraction {M : Mat d K} (h : 0 ≤ M) (g : M ≤ 1) : ‖M‖ ≤ 1 := by
  have a := h.posSemidef.isHermitian
  rw [norm_eig a,pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [Function.comp_apply,RCLike.norm_ofReal,abs_of_nonneg (h.posSemidef.eigenvalues_nonneg i)]
  exact (le_algebraMap_iff_spectrum_le (show IsSelfAdjoint M from a)).mp
    (by simpa using g : M ≤ algebraMap ℝ _ 1) _ (a.eigenvalues_mem_spectrum_real i)

/-- No smaller nonnegative coefficient can hold on the negative side, even on n-space. -/
theorem lower_sharp (hn : 4 ≤ n) (K : Type*) [RCLike K] {c : ℝ} (hc : 0 ≤ c)
    (lt : c < rate n) :
    ∃ A : Fin n → Mat (Fin n × Fin 1) K, (∀ i, 0 ≤ A i) ∧
      ¬ (-(c * ‖S A‖^3)) • S A ≤ F₄ A := by
  have hp := Recht.rate_pos hn
  let δ := min (1/2) ((rate n-c)/(4*rate n))
  have hd : 0 < δ := lt_min (by norm_num) (div_pos (sub_pos.mpr lt) (by positivity))
  have hu : δ ≤ 1/2 := min_le_left _ _
  have hv : δ*(4*rate n) ≤ rate n-c := (le_div_iff₀ (by positivity : 0 < 4*rate n)).mp
    (min_le_right _ _)
  have gap : c < rate n*(1-δ)^3 := by
    have g : 1-4*δ < (1-δ)^3 := by nlinarith [mul_nonneg (sq_nonneg δ) (show 0 ≤ 3-δ by linarith)]
    linarith only [hv,mul_lt_mul_of_pos_left g hp]
  obtain ⟨Q,q,t,v⟩ := flat hn K
  obtain ⟨A,ha,s,f⟩ := model hn q (coord (Fin 1) K)
    (fun i => ⟨by simp [coord,diagonal_conjTranspose],by rw [coord_mul,ite_eq_left rfl]⟩)
    coord_sum (fun i j ne => by rw [coord_mul,ite_eq_right ne]) v hd
  have sn := contraction (Spos ha) (show S A ≤ 1 by
    rw [s]; exact sub_le_self _ (scalePos (by linarith) q.pos))
  have bound := mul_le_of_le_one_right hc (pow_le_one₀ (norm_nonneg _) sn (n := 3))
  have sq : Q * S A * Q = δ • Q := by
    rw [s,mul_sub,Matrix.mul_one,mul_smul_comm,q.sq,sub_mul,q.sq,smul_mul_assoc,q.sq]
    module
  refine ⟨A,ha,fun bad => ?_⟩
  have z := tr_nn ((sub_nonneg.mpr bad).posSemidef.conjTranspose_mul_mul_same Q).nonneg
  rw [q.adj,mul_sub,sub_mul,f,mul_smul_comm,smul_mul_assoc,sq,tr_sub,tr_smul,tr_smul,
    tr_smul,t] at z
  linarith only [z,mul_lt_mul_of_pos_right (bound.trans_lt gap) hd]

end
end UI4
