module

public import Zhang.Norm

/-! From a Hermitian sandwich to arbitrary two-sided unitarily invariant norms.
Pinch in an eigenbasis and contract the diagonal, one coordinate at a time. -/

@[expose] public section
open Matrix Zhang Finset
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
namespace Cubic
noncomputable section
set_option maxHeartbeats 800000
variable {d K : Type*} [Fintype d] [DecidableEq d] [RCLike K]

/-- Only the seminorm laws and invariance under left and right unitaries are used. -/
structure Invariant (N : Mat d K → ℝ) : Prop where
  nonneg : ∀ X, 0 ≤ N X
  hom : ∀ a : ℝ, 0 ≤ a → ∀ X, N (a • X) = a * N X
  add : ∀ X Y, N (X + Y) ≤ N X + N Y
  unitary : ∀ U V : Mat d K, U ∈ unitaryGroup d K → V ∈ unitaryGroup d K →
    ∀ X, N (U * X * V) = N X

/-- The norm of every orthogonal projection onto a unit vector is one. -/
def Normalized (N : Mat d K → ℝ) :=
  ∀ u : d → K, star u ⬝ᵥ u = 1 → N (vecMulVec u (star u)) = 1

namespace Invariant
variable {N : Mat d K → ℝ}

lemma mix (g : Invariant N) {X Y : Mat d K} (e : N Y = N X) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = 1) :
    N (a • X + b • Y) ≤ N X := by
  apply (g.add _ _).trans
  rw [g.hom a ha,g.hom b hb,e,← add_mul,h,one_mul]

def flip (i : d) : Mat d K := diagonal fun j => if j = i then -1 else 1

lemma flip_unitary (i : d) : flip i ∈ unitaryGroup d K := by
  rw [mem_unitaryGroup_iff,flip,star_eq_conjTranspose,diagonal_conjTranspose,
    diagonal_mul_diagonal,← diagonal_one]
  congr 1
  funext j
  by_cases h : j = i <;> simp [h]

def pinch (s : Finset d) (X : Mat d K) : Mat d K :=
  Matrix.of fun i j => if i = j ∨ (i ∉ s ∧ j ∉ s) then X i j else 0

lemma pinch_step (s : Finset d) (i : d) (X : Mat d K) :
    pinch (insert i s) X = (1/2 : ℝ) • pinch s X +
      (1/2 : ℝ) • (flip i * pinch s X * flip i) := by
  ext j k
  simp only [Matrix.add_apply,Matrix.smul_apply,flip,mul_diagonal,diagonal_mul,pinch,of_apply,mem_insert]
  split_ifs <;> simp only [neg_mul,mul_neg,one_mul,mul_one,neg_neg] <;>
    first | module | grind

lemma diagonal_le (g : Invariant N) (X : Mat d K) :
    N (diagonal fun i => X i i) ≤ N X := by
  have h (s : Finset d) : N (pinch s X) ≤ N X := by
    induction s using Finset.induction_on with
    | empty =>
      have e : pinch ∅ X = X := by ext; simp [pinch]
      rw [e]
    | @insert i s _ ih =>
      rw [pinch_step]
      exact le_trans (g.mix (g.unitary _ _ (flip_unitary i) (flip_unitary i) _)
        (by norm_num) (by norm_num) (by norm_num)) ih
  have e : pinch univ X = diagonal fun i => X i i := by
    ext i j
    by_cases hij : i = j <;> simp [pinch,hij]
  rw [← e]
  exact h univ

def diagR (x : d → ℝ) : Mat d K := diagonal (RCLike.ofReal ∘ x)

lemma replace (g : Invariant N) (x : d → ℝ) (i : d) (r : ℝ) (hr : |r| ≤ x i) :
    N (diagR (Function.update x i r)) ≤ N (diagR x) := by
  by_cases h : x i = 0
  · have e := abs_nonpos_iff.mp (hr.trans_eq h)
    rw [e,← h,Function.update_eq_self]
  have hp : 0 < x i := lt_of_le_of_ne ((abs_nonneg _).trans hr) (Ne.symm h)
  obtain ⟨hl,hu⟩ := abs_le.mp hr
  let a := (x i+r)/(2*x i)
  let b := (x i-r)/(2*x i)
  have e : diagR (K := K) (Function.update x i r) =
      a • diagR x + b • (flip i * diagR x * 1) := by
    rw [Matrix.mul_one,flip,diagR,diagR,diagonal_mul_diagonal,← diagonal_smul,
      ← diagonal_smul,diagonal_add]
    congr 1
    funext j
    by_cases hj : j = i
    · subst j
      simp only [Function.comp_apply,Function.update_self,ite_true,
        Pi.smul_apply,neg_mul,one_mul,RCLike.real_smul_eq_coe_mul]
      rw [← RCLike.ofReal_neg,← RCLike.ofReal_mul,← RCLike.ofReal_mul,← RCLike.ofReal_add]
      congr 1
      unfold a b
      field_simp
      ring
    · simp only [Function.comp_apply,Function.update_of_ne hj,hj,ite_false,
        Pi.smul_apply,one_mul,← add_smul]
      rw [show a + b = 1 by unfold a b; field_simp; ring,one_smul]
  rw [e]
  exact g.mix (g.unitary _ _ (flip_unitary i) (one_mem _) _)
    (div_nonneg (by linarith) (by positivity)) (div_nonneg (by linarith) (by positivity))
    (by unfold a b; field_simp; ring)

lemma contract (g : Invariant N) {x y : d → ℝ} (h : ∀ i, |x i| ≤ y i) :
    N (diagR x) ≤ N (diagR y) := by
  let f := fun (s : Finset d) i => if i ∈ s then x i else y i
  have l (s : Finset d) : N (diagR (f s)) ≤ N (diagR y) := by
    induction s using Finset.induction_on with
    | empty => simp [f]
    | @insert i s hi ih =>
      have e : f (insert i s) = Function.update (f s) i (x i) := by
        funext j
        by_cases hj : j = i <;> simp [f,hj]
      rw [e]
      exact (g.replace _ _ _ (by simpa [f,hi] using h i)).trans ih
  simpa [f] using l univ

lemma eig (g : Invariant N) {X : Mat d K} (hx : X.IsHermitian) :
    N (diagR hx.eigenvalues) = N X := by
  rw [diagR,← hx.conjStarAlgAut_star_eigenvectorUnitary,Unitary.conjStarAlgAut_star_apply,
    ← Unitary.coe_star]
  exact g.unitary _ _ (star hx.eigenvectorUnitary).property hx.eigenvectorUnitary.property _

omit [Fintype d] [DecidableEq d] in
lemma re_diag_mono {X Y : Mat d K} (h : X ≤ Y) (i : d) :
    RCLike.re (X i i) ≤ RCLike.re (Y i i) := by
  have e := (RCLike.nonneg_iff.mp ((le_iff.mp h).diag_nonneg (i := i))).1
  simpa using e

lemma conj_mono {X Y : Mat d K} (h : X ≤ Y) (U : Mat d K) :
    Uᴴ * X * U ≤ Uᴴ * Y * U := by
  apply sub_nonneg.mp
  simpa only [mul_sub,sub_mul] using ((cert (sub_nonneg.mpr h)).sand U).pos

/-- A Hermitian sandwich implies domination in every invariant seminorm. -/
theorem of_sandwich (g : Invariant N) {X Y : Mat d K}
    (hy : 0 ≤ Y) (lo : -Y ≤ X) (hi : X ≤ Y) : N X ≤ N Y := by
  have hx : X.IsHermitian := by
    have e := herm (sub_nonneg.mpr hi)
    rw [conjTranspose_sub,herm hy] at e
    exact sub_right_injective e
  let U : Mat d K := hx.eigenvectorUnitary
  let B := Uᴴ * Y * U
  have hb : 0 ≤ B := ((cert hy).sand U).pos
  have e : Uᴴ * X * U = diagR hx.eigenvalues := by
    rw [diagR,← hx.conjStarAlgAut_star_eigenvectorUnitary,Unitary.conjStarAlgAut_star_apply]
    rfl
  have b (i : d) : |hx.eigenvalues i| ≤ RCLike.re (B i i) := by
    have l := conj_mono lo U
    have r := conj_mono hi U
    rw [e,mul_neg,neg_mul] at l
    rw [e] at r
    rw [abs_le]
    constructor
    · simpa [diagR,B] using re_diag_mono l i
    · simpa [diagR,B] using re_diag_mono r i
  rw [← g.eig hx]
  apply (g.contract b).trans
  have eq : diagR (K := K) (fun i => RCLike.re (B i i)) = diagonal fun i => B i i := by
    unfold diagR
    congr 1
    funext i
    exact RCLike.conj_eq_iff_re.mp (hb.posSemidef.isHermitian.apply i i)
  rw [eq]
  apply (g.diagonal_le B).trans
  exact (g.unitary _ _ (star hx.eigenvectorUnitary).property hx.eigenvectorUnitary.property Y).le

lemma single_norm (h : Normalized N) (i : d) : N (Matrix.single i i 1) = 1 := by
  have e := h (Pi.single i 1) (by simp [dotProduct,Pi.single_apply])
  have eq : vecMulVec (Pi.single i (1 : K)) (star (Pi.single i 1)) = Matrix.single i i 1 := by
    ext j k
    by_cases hj : j = i <;> by_cases hk : k = i <;>
      simp [vecMulVec,Pi.single_apply,hj,hk,Ne.symm]
  rwa [eq] at e

/-- Rank-one normalization suffices for domination of the operator norm on PSD inputs. -/
theorem op_le (g : Invariant N) (h : Normalized N) {X : Mat d K} (hx : 0 ≤ X) :
    ‖X‖ ≤ N X := by
  let H := hx.posSemidef.isHermitian
  rw [norm_eig H,pi_norm_le_iff_of_nonneg (g.nonneg _)]
  intro i
  have p := hx.posSemidef.eigenvalues_nonneg
  simp only [Function.comp_apply,RCLike.norm_ofReal,abs_of_nonneg (p i)]
  let x : d → ℝ := Pi.single i (H.eigenvalues i)
  have b (j : d) : |x j| ≤ H.eigenvalues j := by
    by_cases e : j = i
    · simp [x,e,abs_of_nonneg (p i)]
    · simpa [x,e] using p j
  have eq : diagR (K := K) x = H.eigenvalues i • Matrix.single i i 1 := by
    rw [diagR,← diagonal_single,← diagonal_smul]
    congr 1
    funext j
    by_cases e : j = i <;> simp [x,e,RCLike.real_smul_eq_coe_mul]
  have l := g.contract b
  rw [g.eig H,eq,g.hom _ (p i),single_norm h,mul_one] at l
  exact l

end Invariant

/-- A concrete normalized norm in every dimension over either field. -/
theorem operator_norm :
    Invariant (fun X : Mat d K => ‖X‖) ∧ Normalized (fun X : Mat d K => ‖X‖) := by
  refine ⟨⟨norm_nonneg,?_,norm_add_le,?_⟩,?_⟩
  · intro a ha X
    rw [norm_real,Real.norm_of_nonneg ha]
  · intro U V hu hv X
    exact (CStarRing.norm_mul_coe_unitary (U * X) ⟨V,hv⟩).trans
      (CStarRing.norm_coe_unitary_mul ⟨U,hu⟩ X)
  · intro u hu
    let P := vecMulVec u (star u)
    have hp : P ≠ 0 := by
      intro h
      have e : P *ᵥ u = u := by simp [P,vecMulVec_mulVec,hu]
      rw [h,zero_mulVec] at e
      rw [← e] at hu
      simp at hu
    have e : star P * P = P := by
      rw [star_eq_conjTranspose]
      simp only [P,conjTranspose_vecMulVec,star_star,vecMulVec_mul_vecMulVec,hu,one_smul]
    apply mul_left_cancel₀ (norm_ne_zero_iff.mpr hp)
    rw [← CStarRing.norm_star_mul_self,e,mul_one]

end
end Cubic
