module

public import Zhang.Numerals
public import Norms.Trace
public import Norms.Signed

@[expose] public section

open Matrix Finset Zhang
open scoped MatrixOrder ComplexOrder
namespace Recht.Two
noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
variable {d m K : Type*} [Fintype d] [DecidableEq d] [Fintype m] [DecidableEq m] [RCLike K]
variable {X Y P Q R : Mat d K} {k : ℕ}
variable {n : ℕ} {A : Fin n → Mat d K}

/-- For arbitrary square matrices, sum the leading eigenvalues of |X| = √(X* X). -/
def kyFanNorm (X : Mat d K) (k : ℕ) :=
  ky (CFC.sqrt_nonneg (Xᴴ * X)).posSemidef.isHermitian k

lemma spec_pos (U : unitaryGroup d K) {f : d → ℝ} (h : ∀ i, 0 ≤ f i) :
    0 ≤ spec U f := by
  have a : (diagR f : Mat d K).PosSemidef :=
    posSemidef_diagonal_iff.mpr fun i => by simp [h]
  exact (a.mul_mul_conjTranspose_same U.val).nonneg

lemma spec_fan (U : unitaryGroup d K) {f : d → ℝ} (nn : ∀ i, 0 ≤ f i)
    (r : ℝ) (hr : 0 ≤ r) (e : X = r • spec U f) (h : 0 ≤ X)
    (hk : k ≤ Fintype.card d) : ky h.posSemidef.isHermitian k = r * fan f k := by
  apply le_antisymm
  · obtain ⟨P,p,t,s⟩ := positive_attain h hk
    rw [← s,e,mul_smul_comm,tr_smul]
    exact mul_le_mul_of_nonneg_left (test_bound U f nn hk p.pos p.le t.le) hr
  · let I := tops f hk
    let P := spec U (fun i => if i ∈ I then 1 else 0)
    have p : Proj P := by
      refine ⟨spec_adj ..,?_⟩
      unfold P
      rw [spec_mul]
      congr 1
      funext i
      split <;> simp
    have t : tr P = k := by simp [P,I,tr_spec]
    apply le_trans _ (ky_bound h.posSemidef.isHermitian hk p.pos p.le t.le)
    rw [e,mul_smul_comm,tr_smul,fan_eq _ hk]
    simp [P,spec_mul,tr_spec,ite_mul,I]

lemma abs_spec (h : X.IsHermitian) :
    CFC.sqrt (Xᴴ * X) = spec h.eigenvectorUnitary (fun i => |h.eigenvalues i|) := by
  apply (CFC.sqrt_eq_iff _ _ (posSemidef_conjTranspose_mul_self _).nonneg
    (spec_pos _ fun _ => abs_nonneg _)).mpr
  conv_rhs => rw [h.eq,spectral h]
  rw [spec_mul,spec_mul]
  congr 1
  funext i
  rw [← sq,sq_abs,sq]

lemma singular_scale (h : X.IsHermitian) {r : ℝ} (hr : 0 ≤ r) (k : ℕ) :
    kyFanNorm (r • X) k = r * ky h k := by
  have e : CFC.sqrt ((r • X)ᴴ * (r • X)) =
      r • spec h.eigenvectorUnitary (fun i => |h.eigenvalues i|) := by
    rw [← abs_spec h]
    apply (CFC.sqrt_eq_iff _ _ (posSemidef_conjTranspose_mul_self _).nonneg
      (scalePos hr (CFC.sqrt_nonneg _))).mpr
    simp only [conjTranspose_smul,star_trivial,smul_mul_assoc,mul_smul_comm,
      CFC.sqrt_mul_sqrt_self _ (posSemidef_conjTranspose_mul_self X).nonneg]
  simpa only [kyFanNorm,ky,fan,min_assoc,min_self] using
    spec_fan _ (fun i => abs_nonneg (h.eigenvalues i)) _ hr e (CFC.sqrt_nonneg _)
      (min_le_right k (Fintype.card d))

lemma singular_eq (h : X.IsHermitian) (k : ℕ) : kyFanNorm X k = ky h k := by
  simpa using singular_scale h zero_le_one k

open scoped AMGMNumerals in
def negPart (X : Mat d K) := (1/2:ℝ) • (CFC.sqrt (Xᴴ * X) - X)

lemma negative_eq (h : X.IsHermitian) (k : ℕ) :
    kyFanNorm (negPart X) k = negative h k := by
  let f := fun i => max (-h.eigenvalues i) 0
  have nn : ∀ i, 0 ≤ f i := fun i => le_max_right _ _
  have e : negPart X = spec h.eigenvectorUnitary f := by
    rw [negPart,abs_spec h]
    conv_lhs => rhs; rhs; rw [spectral h]
    have a : (1/2:ℝ) • (diagR (fun i => |h.eigenvalues i|) - diagR h.eigenvalues : Mat d K) =
        diagR f := by
      rw [diagR,diagR,diagR,diagonal_sub,← diagonal_smul]
      congr 1
      funext i
      simp only [Pi.smul_apply,Function.comp_apply,RCLike.real_smul_eq_coe_mul,
        ← RCLike.ofReal_sub,← RCLike.ofReal_mul]
      congr 1
      unfold f
      rw [abs_eq_max_neg]
      grind
    unfold spec
    rw [← sub_mul,← mul_sub,← smul_mul_assoc,← mul_smul_comm,a]
  have b : 0 ≤ negPart X := e.symm ▸ spec_pos _ nn
  rw [singular_eq b.posSemidef.isHermitian]
  simpa only [negative,ky,fan,min_assoc,min_self,one_mul] using
    spec_fan h.eigenvectorUnitary nn 1 zero_le_one (by rw [one_smul,e]) b
      (min_le_right k (Fintype.card d))

theorem kyFan_signed (hn : 2 ≤ n) (ha : ∀ i, 0 ≤ A i) (k : ℕ) :
    kyFanNorm (negPart (T A)) k ≤ kyFanNorm (B A) k / 4 := by
  rw [negative_eq (th hn ha),singular_eq (bh ha)]
  exact negative_kyFan hn ha k

/-- Both normalized averages, with singular values defined via the Gram matrix. -/
theorem kyFan_averages (hn : 2 ≤ n) (ha : ∀ i, 0 ≤ A i) (k : ℕ) :
    kyFanNorm (((n:ℝ) * ((n:ℝ) - 1))⁻¹ • F₂ A) k ≤ kyFanNorm ((avg n • S A)^2) k := by
  obtain ⟨c,e,f⟩ := averages hn A
  rw [e,f,singular_scale (th hn ha) c.le,singular_scale (bh ha) c.le]
  exact mul_le_mul_of_nonneg_left (kyFan hn ha k) c.le

theorem kyFan_eq_iff (hn : 2 ≤ n) (ha : ∀ i, 0 ≤ A i) (hk : k ≤ Fintype.card d) :
    kyFanNorm (((n:ℝ) * ((n:ℝ) - 1))⁻¹ • F₂ A) k = kyFanNorm ((avg n • S A)^2) k ↔
      TopCommon ha k := by
  obtain ⟨c,e,f⟩ := averages hn A
  rw [e,f,singular_scale (th hn ha) c.le,singular_scale (bh ha) c.le,
    mul_right_inj' c.ne']
  exact (comparison hn ha hk).2

lemma supported {C : Mat d K} (p : Proj P) (a : 0 ≤ C) (b : C ≤ 1 - P) :
    C * (1-P) = C ∧ (1-P) * C = C := by
  have h := tr_prod p.pos (sub_nonneg.mpr b)
  rw [mul_sub,mul_sub,Matrix.mul_one,p.sq,sub_self,tr_sub,show tr (0 : Mat d K) = 0 by simp [tr]] at h
  have e : CFC.sqrt C * P = 0 := by
    apply gram_zero
    rw [conjTranspose_mul,p.adj,herm (CFC.sqrt_nonneg _),← Matrix.mul_assoc,cyc _ P,
      ← Matrix.mul_assoc,← Matrix.mul_assoc,p.sq,Matrix.mul_assoc,CFC.sqrt_mul_sqrt_self C a]
    linarith only [h,tr_prod p.pos a]
  have u : C * (1-P) = C := by
    rw [mul_sub,Matrix.mul_one,← CFC.sqrt_mul_sqrt_self C a,Matrix.mul_assoc _ _ P,e,
      Matrix.mul_zero,sub_zero]
  exact ⟨u,by simpa [p.adj,herm a] using congrArg conjTranspose u⟩

/-- The compressed signed estimate (*) on the input space. Orthogonality of P
and Q is unnecessary because the mixed terms cancel for any projections. -/
theorem signed_compression (hn : 2 ≤ n) (ha : ∀ i, 0 ≤ A i)
    (p : Proj P) (q : Proj Q) (t : tr Q = k) :
    tr ((P-Q)*T A) ≤ tr (P*B A) + kyFanNorm ((1-P)*B A*(1-P)) k / 4 := by
  have hk : k ≤ Fintype.card d := by
    have l := tr_mono q.le
    rw [t,trace_one] at l
    exact_mod_cast l
  obtain ⟨C,a,b,u,h⟩ := signed_test hn ha p q
  have m : ((1-P)*B A*(1-P)).IsHermitian := by
    exact show _ᴴ = _ by simp only [conjTranspose_mul,p.compl.adj,herm (b_pos ha),Matrix.mul_assoc]
  have g := ky_bound m hk a (b.trans p.compl.le) (u.trans_eq t)
  obtain ⟨x,y⟩ := supported p a b
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,x,cyc,← Matrix.mul_assoc,y] at g
  rw [sub_mul,tr_sub,singular_eq m]
  linarith only [g,h]
