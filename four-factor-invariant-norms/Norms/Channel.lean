module

public import Norms.Polar

@[expose] public section

open Matrix Finset Zhang
open scoped MatrixOrder ComplexOrder
namespace Recht.Two
noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
variable {d m K : Type*} [Fintype d] [DecidableEq d] [Fintype m] [DecidableEq m] [RCLike K]
variable {X Y P Q R : Mat d K} {k : ℕ}
variable {n : ℕ} {L : Fin n → Mat m K} {c : ℝ}

structure Channel (L : Fin n → Mat m K) (c : ℝ) : Prop where
  pos : 0 < c
  adj : ∀ i, (L i)ᴴ = L i
  total : ∑ i, L i * L i = c • (1 : Mat m K)

def phi (L : Fin n → Mat m K) (c : ℝ) (E : Mat m K) :=
  c⁻¹ • ∑ i, L i * E * L i

variable {E V W : Mat m K}
lemma Channel.effect (l : Channel L c) (p : Proj E) :
    0 ≤ phi L c E ∧ phi L c E ≤ 1 ∧ tr (phi L c E) = tr E := by
  have nn {X} (h : Proj X) : 0 ≤ phi L c X := by
    apply scalePos (inv_nonneg.mpr l.pos.le)
    exact sum_nonneg fun i _ => by
      simpa only [l.adj] using (h.pos.posSemidef.conjTranspose_mul_mul_same (L i)).nonneg
  refine ⟨nn p,sub_nonneg.mp ?_,?_⟩
  · simpa only [phi,mul_sub,sub_mul,Matrix.mul_one,sum_sub_distrib,l.total,smul_sub,
      inv_smul_smul₀ l.pos.ne'] using nn p.compl
  · have f (i) : tr (L i * E * L i) = tr (L i * L i * E) := by
      rw [cyc,← Matrix.mul_assoc]
    simp only [phi,tr_smul,tr_sum,f]
    rw [← tr_sum,← sum_mul,l.total,smul_mul_assoc,Matrix.one_mul,tr_smul,inv_mul_cancel_left₀ l.pos.ne']

/-- The error in the channel inequality is a squared Frobenius norm. -/
lemma square_step (p : Proj E) (v : Vᴴ = V) (w : Wᴴ = W) (e : E * V = V)
    {M : Mat m K} (h : Mᴴ = M) :
    let Z := W * M * E - (2:ℝ) • (M * V)
    tr (Zᴴ * Z) = tr (M * E * M * (W*W)) -
      4 * tr (V * M * W * M) + 4 * tr (M * M * (V*V)) := by
  have e' : V * E = V := by simpa [p.adj,v] using congrArg conjTranspose e
  have a : tr (E * M * W * (W * M * E)) = tr (M * E * M * (W * W)) := by
    simp only [Matrix.mul_assoc]
    rw [rot E M,rot M E]
    simp only [Matrix.mul_assoc,p.sq]
    rw [rot E M]; simp only [Matrix.mul_assoc]
  have b : tr (E * M * W * (M * V)) = tr (V * M * W * M) := by
    rw [← Matrix.mul_assoc,cyc,← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.mul_assoc,e']
  have b' : tr (V * M * (W * M * E)) = tr (V * M * W * M) := by
    rw [← Matrix.mul_assoc,cyc,← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.mul_assoc,e]
  have d : tr (V * M * (M * V)) = tr (M * M * (V*V)) := by
    simp only [Matrix.mul_assoc]
    rw [rot V M,Matrix.mul_assoc M V]
  dsimp only
  rw [conjTranspose_sub,conjTranspose_mul,conjTranspose_mul,conjTranspose_smul,
    star_trivial,conjTranspose_mul,p.adj,h,w,v,← Matrix.mul_assoc E]
  simp only [sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,tr_sub,tr_smul,a,b,b',d]
  ring

lemma Channel.square (l : Channel L c) (p : Proj E) (v : Vᴴ = V) (w : Wᴴ = W)
    (e : E * V = V) :
    let gap := tr (phi L c E * (W*W)) - 4 * (c⁻¹ * ∑ i, tr (V * L i * W * L i)) +
      4 * tr (V*V)
    0 ≤ gap ∧ (gap = 0 → ∀ i, W * L i * E = (2:ℝ) • (L i * V)) := by
  let Z := fun i => W * L i * E - (2:ℝ) • (L i * V)
  have a : c⁻¹ * ∑ i, tr ((Z i)ᴴ * Z i) =
      tr (phi L c E * (W*W)) - 4 * (c⁻¹ * ∑ i, tr (V * L i * W * L i)) +
      4 * tr (V*V) := by
    unfold Z
    simp only [square_step p v w e (l.adj _),sum_add_distrib,sum_sub_distrib,← mul_sum,
      ← tr_sum,← sum_mul,l.total,phi,smul_mul_assoc,Matrix.one_mul,tr_smul]
    field_simp [l.pos.ne']
  dsimp only
  rw [← a]
  refine ⟨mul_nonneg (inv_nonneg.mpr l.pos.le) (sum_nonneg fun i _ => gram_nn _),?_⟩
  intro z i
  exact sub_eq_zero.mp (gram_zero ((sum_eq_zero_iff_of_nonneg
    (fun j _ => gram_nn (Z j))).mp ((mul_eq_zero.mp z).resolve_left (inv_ne_zero l.pos.ne'))
      i (mem_univ i)))

lemma compress_trace (D : Matrix m d K) (q : Proj Q) :
    tr (liftM D Q * liftM D Q) ≤ tr (Q * ((Dᴴ*D)*(Dᴴ*D))) ∧
    (tr (liftM D Q * liftM D Q) = tr (Q * ((Dᴴ*D)*(Dᴴ*D))) →
      (Dᴴ*D)*Q = Q*(Dᴴ*D)) := by
  let S := Dᴴ*D
  have s : Sᴴ = S := by simp [S]
  let Z := (1-Q) * S * Q
  have a : tr (Zᴴ*Z) = tr (Q*(S*S)) - tr (liftM D Q * liftM D Q) := by
    have e : Zᴴ * Z = Q * S * ((1-Q) * S) * Q := by
      unfold Z
      rw [conjTranspose_mul,conjTranspose_mul,q.adj,s,q.compl.adj]
      simp only [← Matrix.mul_assoc]
      rw [Matrix.mul_assoc _ (1-Q) (1-Q),q.compl.sq]
    rw [e,cyc,← Matrix.mul_assoc Q (Q*S),← Matrix.mul_assoc Q Q,q.sq,
      sub_mul,Matrix.one_mul,mul_sub,tr_sub,Matrix.mul_assoc]
    simp only [liftM,S,Matrix.mul_assoc]
    rw [rot D Q]
    simp only [Matrix.mul_assoc]
  have l := gram_nn Z
  rw [a,sub_nonneg] at l
  refine ⟨l,fun eq => ?_⟩
  have z := gram_zero (a.trans (sub_eq_zero.mpr eq.symm))
  unfold Z at z
  rw [sub_mul,Matrix.one_mul,sub_mul,sub_eq_zero] at z
  have t := congrArg conjTranspose z
  simp only [conjTranspose_mul,q.adj,s,← Matrix.mul_assoc] at t
  exact z.trans t.symm

def cost (c : ℝ) (Z : Fin n → Mat d K) (Q R : Mat d K) :=
  c⁻¹ * ∑ i, tr (Q * Z i * R * Z i)

/-- A test supported in R pays for the negative contribution. Equality records
the reducing projection and all intertwining equations before compression. -/
theorem Channel.estimate (l : Channel L c) (D : Matrix m d K) {Z : Fin n → Mat d K}
    (z : ∀ i, Dᴴ * L i * D = Z i) (g : Dᴴ * D = X) (q : Proj Q) (r : Proj R) :
    ∃ C : Mat d K, 0 ≤ C ∧ C ≤ R ∧ tr C ≤ tr Q ∧
      cost c Z Q R - tr (Q * (X*X)) ≤ tr (C * (X*X)) / 4 ∧
      (cost c Z Q R - tr (Q * (X*X)) = tr (C * (X*X)) / 4 →
        X * Q = Q * X ∧ ∀ i, D * R * Z i * Q = (2:ℝ) • (L i * D * X * Q)) := by
  obtain ⟨E,p,t,e⟩ := support D q
  obtain ⟨a,b,u⟩ := l.effect p
  obtain ⟨C,h,j,k,w⟩ := transport D r a b
  rw [u] at k
  obtain ⟨v,y⟩ := compress_trace D q
  rw [g] at w v y
  obtain ⟨s,f⟩ := l.square p (V := liftM D Q) (W := liftM D R)
    (by simp [liftM,q.adj,Matrix.mul_assoc]) (by simp [liftM,r.adj,Matrix.mul_assoc])
    (by unfold liftM; rw [← Matrix.mul_assoc,e])
  have id : c⁻¹ * ∑ i, tr (liftM D Q * L i * liftM D R * L i) = cost c Z Q R := by
    unfold cost
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [← z]
    simp only [liftM,Matrix.mul_assoc]
    rw [rot D Q]
    simp only [Matrix.mul_assoc]
  rw [id] at s f
  refine ⟨C,h,j,k.trans t,by linarith only [s,v,w],fun eq => ?_⟩
  have comm := y (by linarith only [eq,s,v,w])
  refine ⟨comm,fun i => ?_⟩
  have a' := congrArg (fun M => M * (D * Q)) (f (by linarith only [eq,s,v,w]) i)
  rw [Matrix.mul_assoc _ E,e,Matrix.smul_mul,Matrix.mul_assoc (L i) (liftM D Q)] at a'
  have b' : liftM D Q * (D * Q) = D * X * Q := by
    rw [liftM,Matrix.mul_assoc _ Dᴴ,← Matrix.mul_assoc Dᴴ,g,Matrix.mul_assoc D Q,
      ← Matrix.mul_assoc Q,← comm,Matrix.mul_assoc X,q.sq,Matrix.mul_assoc]
  rw [b'] at a'
  rw [← z]
  simpa only [liftM,Matrix.mul_assoc] using a'
