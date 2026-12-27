module

public import Norms.Spectral

@[expose] public section

/-! Rectangular polar transport. Both null spaces are allowed. -/
open Matrix Finset Zhang
open scoped MatrixOrder ComplexOrder
namespace Recht.Two
noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
variable {d m K : Type*} [Fintype d] [DecidableEq d] [Fintype m] [DecidableEq m] [RCLike K]
variable {X Y P Q R : Mat d K} {k : ℕ}

lemma invsqrt (h : 0 ≤ X) :
    ∃ N : Mat d K, Nᴴ = N ∧ N * X = X * N ∧
      N * X * N * X = X ∧ N * X * N * N = N := by
  let u := h.posSemidef.isHermitian.eigenvectorUnitary
  let f := h.posSemidef.isHermitian.eigenvalues
  let g := fun i => (Real.sqrt (f i))⁻¹
  have e : X = spec u f := spectral _
  have sq (i) : g i * f i * g i * f i = f i ∧ g i * f i * g i * g i = g i := by
    have l : 0 ≤ f i := h.posSemidef.eigenvalues_nonneg i
    unfold g
    generalize hx : f i = x at *
    rw [← Real.sq_sqrt l, Real.sqrt_sq (Real.sqrt_nonneg _)]
    by_cases z : Real.sqrt x = 0
    · simp [z]
    · constructor <;> field_simp
  refine ⟨spec u g, spec_adj .., ?_⟩
  rw [e]
  simp only [spec_mul]
  exact ⟨congrArg _ (funext fun i => mul_comm _ _),congrArg _ (funext fun i => (sq i).1),
    congrArg _ (funext fun i => (sq i).2)⟩

lemma polar (B : Matrix m d K) (r : Proj R) (br : B * R = B) :
    ∃ U : Matrix m d K, Proj (U * Uᴴ) ∧ Uᴴ * U ≤ R ∧ U * R = U ∧
      U * Uᴴ * B = B ∧ U * (Bᴴ * B) * Uᴴ = B * Bᴴ := by
  let Z := Bᴴ * B
  obtain ⟨N,n,c,a,b⟩ := invsqrt (posSemidef_conjTranspose_mul_self B).nonneg
  let U := B * N
  have e : Uᴴ * U = N * (Bᴴ * B) * N := by simp [U,n,Matrix.mul_assoc]
  have z : Bᴴ * B * R = Bᴴ * B := by rw [Matrix.mul_assoc,br]
  have f : Uᴴ * U * R = Uᴴ * U := by
    rw [e,Matrix.mul_assoc N,← c,← Matrix.mul_assoc,Matrix.mul_assoc _ (Bᴴ * B),z]
  have p : Proj (Uᴴ * U) := by
    refine ⟨by simp,?_⟩
    rw [e,← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.mul_assoc,b,Matrix.mul_assoc N Bᴴ]
  have l : Uᴴ * U ≤ R := by
    have q := (sub_nonneg.mpr p.le).posSemidef.conjTranspose_mul_mul_same R
    have f' : R * (Uᴴ * U) = Uᴴ * U := by
      simpa [r.adj] using congrArg conjTranspose f
    simpa [r.adj,mul_sub,sub_mul,r.sq,f',f] using q.nonneg
  have y : B * (N * (Bᴴ * B) * N) = B := by
    apply sub_eq_zero.mp
    apply conjTranspose_mul_self_eq_zero.mp
    have t : Bᴴ * B * (N * (Bᴴ * B) * N) = Bᴴ * B := by
      simpa only [conjTranspose_mul,conjTranspose_conjTranspose,n,Matrix.mul_assoc] using
        congrArg conjTranspose a
    rw [show B * _ - B = B * (N * (Bᴴ * B) * N - 1) by rw [Matrix.mul_sub, Matrix.mul_one]]
    rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Bᴴ,mul_sub,t,Matrix.mul_one,
      sub_self,Matrix.mul_zero]
  have v : U * Uᴴ * B = B := by
    unfold U
    rw [conjTranspose_mul,n]
    rw [Matrix.mul_assoc N,← c] at y
    simpa only [Matrix.mul_assoc] using y
  refine ⟨U,⟨by simp,?_⟩,l,?_,v,?_⟩
  · rw [← Matrix.mul_assoc,show U * Uᴴ * U = U by
      change U * Uᴴ * (B*N) = B*N
      rw [← Matrix.mul_assoc,v]]
  · have t : U * (Uᴴ * U) = U := by
      rw [← Matrix.mul_assoc]
      change U * Uᴴ * (B*N) = B*N
      rw [← Matrix.mul_assoc,v]
    rw [← t,Matrix.mul_assoc U (Uᴴ * U),f]
  · unfold U
    rw [conjTranspose_mul,n]
    simpa only [Matrix.mul_assoc] using congrArg (· * Bᴴ) y

def liftM (D : Matrix m d K) (R : Mat d K) := D * R * Dᴴ
lemma lift_eq (D : Matrix m d K) (r : Proj R) :
    liftM D R = (D * R) * (D * R)ᴴ := by
  rw [liftM,conjTranspose_mul,r.adj,← Matrix.mul_assoc,Matrix.mul_assoc D R R,r.sq]

lemma support (D : Matrix m d K) (q : Proj Q) :
    ∃ E : Mat m K, Proj E ∧ tr E ≤ tr Q ∧ E * (D*Q) = D*Q := by
  obtain ⟨U,p,l,_,e,_⟩ := polar (D*Q) q (by rw [Matrix.mul_assoc,q.sq])
  exact ⟨_,p,by rw [cyc]; exact tr_mono l,e⟩

lemma transport (D : Matrix m d K) (r : Proj R) {G : Mat m K}
    (g : 0 ≤ G) (l : G ≤ 1) :
    ∃ C : Mat d K, 0 ≤ C ∧ C ≤ R ∧ tr C ≤ tr G ∧
      tr (G * (liftM D R * liftM D R)) ≤ tr (C * ((Dᴴ*D)*(Dᴴ*D))) := by
  let B := D * R
  obtain ⟨U,p,u,e,_,w⟩ := polar B r (by unfold B; rw [Matrix.mul_assoc,r.sq])
  let C := Uᴴ * G * U
  have a : 0 ≤ C := (g.posSemidef.conjTranspose_mul_mul_same U).nonneg
  have b : C ≤ Uᴴ * U := by
    simpa [C,Matrix.mul_sub,Matrix.sub_mul] using
      ((sub_nonneg.mpr l).posSemidef.conjTranspose_mul_mul_same U).nonneg
  have t : tr C ≤ tr G := by
    unfold C
    rw [cyc,← Matrix.mul_assoc]
    exact paid g p.le
  refine ⟨C,a,b.trans u,t,?_⟩
  let S := Dᴴ * D
  have s : Sᴴ = S := by simp [S]
  have f : R * Uᴴ = Uᴴ := by simpa [r.adj] using congrArg conjTranspose e
  have z : Bᴴ * B = R * S * R := by simp [B,S,r.adj,Matrix.mul_assoc]
  have h : liftM D R = U * S * Uᴴ := by
    rw [lift_eq _ r,← show U * (Bᴴ * B) * Uᴴ = (D*R)*(D*R)ᴴ from w,z,
      ← Matrix.mul_assoc,← Matrix.mul_assoc,e,Matrix.mul_assoc _ R,f]
  have j := tr_prod a ((sub_nonneg.mpr (u.trans r.le)).posSemidef.conjTranspose_mul_mul_same S).nonneg
  rw [s,mul_sub,sub_mul,Matrix.mul_one,mul_sub,tr_sub,sub_nonneg] at j
  rw [h]
  apply le_trans (le_of_eq ?_) j
  unfold C
  simp only [Matrix.mul_assoc]
  rw [rot Uᴴ G]
  simp only [Matrix.mul_assoc]
