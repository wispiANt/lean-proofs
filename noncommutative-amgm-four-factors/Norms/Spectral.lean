module

public import Recht.Basic
public import Mathlib.Analysis.Convex.Cone.Extension

@[expose] public section

/-! Trace tests and Ky Fan sums for Hermitian matrices over either field.
The ordering and mass argument adapt weighted-freewan-hayajneh in wispiANt/lean-proofs. -/
open Matrix Finset Zhang
open scoped MatrixOrder ComplexOrder
namespace Recht.Two
noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
variable {d m K : Type*} [Fintype d] [DecidableEq d] [Fintype m] [DecidableEq m] [RCLike K]
variable {X Y P Q R : Mat d K} {k : ℕ}

def tr (X : Mat d K) : ℝ := RCLike.re X.trace
lemma tr_add (X Y : Mat d K) : tr (X+Y) = tr X + tr Y := by simp [tr]
lemma tr_sub (X Y : Mat d K) : tr (X-Y) = tr X - tr Y := by simp [tr]
lemma tr_sum {ι : Type*} [Fintype ι] (f : ι → Mat d K) :
    tr (∑ i, f i) = ∑ i, tr (f i) := by simp [tr,trace_sum]
lemma tr_smul (r : ℝ) (X : Mat d K) : tr (r • X) = r * tr X := by
  simp [tr,trace_smul,RCLike.smul_re]
lemma cyc (A : Matrix d m K) (B : Matrix m d K) : tr (A * B) = tr (B * A) :=
  congrArg _ (trace_mul_comm A B)
lemma rot (A : Matrix d m K) {e : Type*} [Fintype e]
    (B : Matrix m e K) (C : Matrix e d K) :
    tr (A * (B * C)) = tr (B * (C * A)) := by rw [cyc, Matrix.mul_assoc]

structure Proj (P : Mat d K) : Prop where
  adj : Pᴴ = P
  sq : P * P = P

lemma Proj.pos (p : Proj P) : 0 ≤ P := by
  simpa only [p.adj,p.sq] using (posSemidef_conjTranspose_mul_self P).nonneg
lemma Proj.compl (p : Proj P) : Proj (1-P) := by
  constructor
  · simp [p.adj]
  · simp [sub_mul,mul_sub,p.sq]
lemma Proj.le (p : Proj P) : P ≤ 1 := sub_nonneg.mp p.compl.pos

def pref (k : ℕ) (x : ℕ → ℝ) := ∑ i ∈ range k, x i
section
variable {dim : Type*} [Fintype dim]
def Top (d : dim → ℝ) (I : Finset dim) := ∀ i ∈ I, ∀ j ∉ I, d j ≤ d i

theorem Top.weight {d w : dim → ℝ} {I : Finset dim} (h : Top d I)
    (hw : ∀ i, 0 ≤ w i) (cap : ∀ i, w i ≤ 1) (nn : ∀ i, 0 ≤ d i) (tot : ∑ i, w i ≤ (I.card : ℝ)) :
    ∑ i, w i * d i ≤ ∑ i ∈ I, d i := by
  classical
  by_cases e : I.Nonempty
  · obtain ⟨i,hi,lo⟩ := exists_min_image I d e
    have q : ∑ j, w j * (d j - d i) ≤ ∑ j ∈ I, (d j - d i) := by
      apply le_trans (b := ∑ j ∈ I, w j * (d j - d i))
      · rw [← sum_sdiff (subset_univ I)]
        exact add_le_of_nonpos_left (sum_nonpos fun j hj =>
          mul_nonpos_of_nonneg_of_nonpos (hw j) (sub_nonpos.mpr (h i hi j (mem_sdiff.mp hj).2)))
      · exact sum_le_sum fun j hj => mul_le_of_le_one_left (sub_nonneg.mpr (lo j hj)) (cap j)
    simp only [mul_sub,sum_sub_distrib,← sum_mul,sum_const,nsmul_eq_mul] at q
    linarith [mul_le_mul_of_nonneg_right tot (nn i)]
  · have := not_nonempty_iff_eq_empty.mp e; subst I
    simp at tot
    replace tot := le_antisymm tot (sum_nonneg fun i _ => hw i)
    have z := (sum_eq_zero_iff_of_nonneg (s := univ) (f := w) (fun i _ => hw i)).mp tot
    simp [show w = 0 from funext fun i => z i (mem_univ i)]

variable (d : dim → ℝ)
def order : Fin (Fintype.card dim) ≃ dim :=
  let e := (Fintype.equivFin dim).symm
  Fin.revPerm.trans ((Tuple.sort (d ∘ e)).trans e)

lemma sorted : Antitone (d ∘ order d) := by
  intro i j h
  exact Tuple.monotone_sort (d ∘ (Fintype.equivFin dim).symm) (Fin.rev_le_rev.mpr h)

def seq (f : dim → ℝ) (i : ℕ) : ℝ :=
  if h : i < Fintype.card dim then f (order d ⟨i,h⟩) else 0

def desc := seq d d
lemma desc_pos (hd : ∀ i, 0 < d i) : ∀ i < Fintype.card dim, 0 < desc d i := by
  intro i hi
  simpa [desc,seq,hi] using hd (order d ⟨i,hi⟩)

lemma desc_mono : ∀ i j, i ≤ j → j < Fintype.card dim → desc d j ≤ desc d i := by
  intro i j h hj
  simpa [desc,seq,hj,h.trans_lt hj] using
    sorted d (show (⟨i,h.trans_lt hj⟩ : Fin _) ≤ ⟨j,hj⟩ from h)

def pick (h : k ≤ Fintype.card dim) : Fin k ↪ dim :=
  (Fin.castLEEmb h).trans (order d).toEmbedding

def tops (h : k ≤ Fintype.card dim) := univ.map (pick d h)

@[simp] lemma size (h : k ≤ Fintype.card dim) : (tops d h).card = k := by simp [tops]

lemma best (h : k ≤ Fintype.card dim) : Top d (tops d h) := by
  intro i hi j hj
  obtain ⟨l,_,rfl⟩ := mem_map.mp hi
  obtain ⟨q,rfl⟩ := (order d).surjective j
  have b : k ≤ q.val := by
    by_contra! e
    exact hj (mem_map.mpr ⟨⟨q.val,e⟩,mem_univ _,rfl⟩)
  exact sorted d (show Fin.castLE h l ≤ q from l.isLt.le.trans b)

lemma prefix_eq (h : k ≤ Fintype.card dim) (f : dim → ℝ) :
    pref k (seq d f) = ∑ i ∈ tops d h, f i := by
  rw [pref,← Fin.sum_univ_eq_sum_range,tops,sum_map]
  apply sum_congr rfl
  intro i _
  rw [seq,dite_eq_left (i.isLt.trans_le h)]
  rfl

lemma prefix_map (h : k ≤ Fintype.card dim) (f : ℝ → ℝ) :
    pref k (fun i => f (desc d i)) = ∑ i ∈ tops d h, f (d i) := by
  rw [pref,← Fin.sum_univ_eq_sum_range,tops,sum_map]
  apply sum_congr rfl
  intro i _
  simp only [desc,seq,dite_eq_left (i.isLt.trans_le h)]
  rfl

lemma full (f : dim → ℝ) : pref (Fintype.card dim) (seq d f) = ∑ i, f i := by
  rw [prefix_eq d le_rfl,eq_univ_of_card _ (size d le_rfl)]

end

lemma tr_nn (h : 0 ≤ X) : 0 ≤ tr X := (RCLike.nonneg_iff.mp h.posSemidef.trace_nonneg).1
lemma tr_zero (h : 0 ≤ X) (e : tr X = 0) : X = 0 :=
  h.posSemidef.trace_eq_zero_iff.mp (RCLike.ext (by simpa [tr] using e)
    (by simpa using (RCLike.nonneg_iff.mp h.posSemidef.trace_nonneg).2))
lemma tr_mono (h : X ≤ Y) : tr X ≤ tr Y := by
  simpa only [tr_sub,sub_nonneg] using tr_nn (sub_nonneg.mpr h)
lemma gram_nn (A : Matrix m d K) : 0 ≤ tr (Aᴴ * A) :=
  tr_nn (posSemidef_conjTranspose_mul_self A).nonneg
lemma gram_zero {A : Matrix m d K} (e : tr (Aᴴ * A) = 0) : A = 0 :=
  conjTranspose_mul_self_eq_zero.mp (tr_zero (posSemidef_conjTranspose_mul_self A).nonneg e)

lemma tr_prod (h : 0 ≤ X) (g : 0 ≤ Y) : 0 ≤ tr (X*Y) := by
  have a := tr_nn (g.posSemidef.conjTranspose_mul_mul_same (CFC.sqrt X)).nonneg
  rwa [herm (CFC.sqrt_nonneg _),cyc,← Matrix.mul_assoc,CFC.sqrt_mul_sqrt_self _ h] at a
lemma paid (h : 0 ≤ X) (l : P ≤ 1) : tr (P*X) ≤ tr X := by
  simpa [sub_mul,tr_sub] using tr_prod (sub_nonneg.mpr l) h

def diagR (f : d → ℝ) : Mat d K := diagonal (RCLike.ofReal ∘ f)
def spec (U : unitaryGroup d K) (f : d → ℝ) : Mat d K := U.val * diagR f * U.valᴴ
lemma spectral (h : X.IsHermitian) : X = spec h.eigenvectorUnitary h.eigenvalues := by
  simpa only [spec,diagR,Unitary.conjStarAlgAut_apply,star_eq_conjTranspose] using h.spectral_theorem
lemma spec_adj (U : unitaryGroup d K) (f : d → ℝ) : (spec U f)ᴴ = spec U f := by
  have e : (diagR f : Mat d K)ᴴ = diagR f := by
    unfold diagR
    rw [diagonal_conjTranspose]
    congr 1
    funext i
    simp
  simp [spec,e,Matrix.mul_assoc]
lemma spec_mul (U : unitaryGroup d K) (f g : d → ℝ) :
    spec U f * spec U g = spec U (fun i => f i * g i) := by
  have u : U.valᴴ * U.val = 1 := U.property.1
  unfold spec
  simp only [Matrix.mul_assoc,show ∀ M : Mat d K, U.valᴴ * (U.val * M) = M from
    fun M => by rw [← Matrix.mul_assoc,u,Matrix.one_mul]]
  rw [← Matrix.mul_assoc (diagR f)]
  simp [diagR,diagonal_mul_diagonal,Function.comp_def]
lemma tr_spec (U : unitaryGroup d K) (f : d → ℝ) : tr (spec U f) = ∑ i, f i := by
  have u : U.valᴴ * U.val = 1 := U.property.1
  rw [spec,cyc,← Matrix.mul_assoc,u,Matrix.one_mul]
  simp [tr,diagR]
lemma tr_test (P : Mat d K) (U : unitaryGroup d K) (f : d → ℝ) :
    tr (P * spec U f) = ∑ i, RCLike.re ((U.valᴴ * P * U.val) i i) * f i := by
  rw [spec,← Matrix.mul_assoc,cyc,← Matrix.mul_assoc,← Matrix.mul_assoc]
  simp [tr,trace,diagR]

def fan (f : d → ℝ) (k : ℕ) := pref (min k (Fintype.card d)) (desc f)
/-- Singular values of a Hermitian matrix are the absolute eigenvalues, sorted anew. -/
def ky (h : X.IsHermitian) (k : ℕ) := fan (fun i => |h.eigenvalues i|) k
def negative (h : X.IsHermitian) (k : ℕ) := fan (fun i => max (-h.eigenvalues i) 0) k

lemma fan_eq (f : d → ℝ) (hk : k ≤ Fintype.card d) :
    fan f k = ∑ i ∈ tops f hk, f i := by
  rw [fan,min_eq_left hk]; exact prefix_eq _ _ _
lemma test_bound (U : unitaryGroup d K) (f : d → ℝ) (nn : ∀ i, 0 ≤ f i)
    (hk : k ≤ Fintype.card d) (a : 0 ≤ P) (b : P ≤ 1) (t : tr P ≤ k) :
    tr (P * spec U f) ≤ fan f k := by
  rw [tr_test,fan_eq _ hk]
  apply (best _ hk).weight _ _ nn
  · have u : U.val * U.valᴴ = 1 := U.property.2
    rw [size,← map_sum]
    change tr (U.valᴴ * P * U.val) ≤ _
    rwa [cyc,← Matrix.mul_assoc,u,Matrix.one_mul]
  · exact fun i => (RCLike.nonneg_iff.mp
      ((a.posSemidef.conjTranspose_mul_mul_same U.val).diag_nonneg (i := i))).1
  · intro i
    have u : U.valᴴ * U.val = 1 := U.property.1
    have g := (RCLike.nonneg_iff.mp (((sub_nonneg.mpr b).posSemidef.conjTranspose_mul_mul_same
      U.val).diag_nonneg (i := i))).1
    simpa [mul_sub,sub_mul,u] using g

lemma ky_bound (h : X.IsHermitian) (hk : k ≤ Fintype.card d)
    (a : 0 ≤ P) (b : P ≤ 1) (t : tr P ≤ k) : tr (P*X) ≤ ky h k := by
  apply le_trans _ (test_bound h.eigenvectorUnitary _ (fun i => abs_nonneg (h.eigenvalues i))
    hk a b t)
  conv_lhs => rw [spectral h]
  rw [tr_test,tr_test]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (le_abs_self _)
    (RCLike.nonneg_iff.mp ((a.posSemidef.conjTranspose_mul_mul_same _).diag_nonneg (i := i))).1

lemma neg_bound (h : X.IsHermitian) (hk : k ≤ Fintype.card d)
    (a : 0 ≤ P) (b : P ≤ 1) (t : tr P ≤ k) : -tr (P*X) ≤ negative h k := by
  apply le_trans _ (test_bound h.eigenvectorUnitary _ (fun i => le_max_right (-h.eigenvalues i) 0)
    hk a b t)
  conv_lhs => rw [spectral h]
  rw [tr_test,tr_test,← sum_neg_distrib]
  apply sum_le_sum
  intro i _
  rw [← mul_neg]
  exact mul_le_mul_of_nonneg_left (le_max_left _ _)
    (RCLike.nonneg_iff.mp ((a.posSemidef.conjTranspose_mul_mul_same _).diag_nonneg (i := i))).1

def cut (h : X.IsHermitian) (I : Finset d) :=
  spec h.eigenvectorUnitary (fun i => if i ∈ I then 1 else 0)
lemma cut_proj (h : X.IsHermitian) (I : Finset d) : Proj (cut h I) := by
  refine ⟨spec_adj ..,?_⟩
  unfold cut
  rw [spec_mul]
  congr 1
  funext i
  split <;> simp
lemma cut_tr (h : X.IsHermitian) (I : Finset d) : tr (cut h I) = I.card := by
  simp [cut,tr_spec]
lemma cut_score (h : X.IsHermitian) (I : Finset d) :
    tr (cut h I * X) = ∑ i ∈ I, h.eigenvalues i := by
  conv_lhs => arg 1; rhs; rw [spectral h]
  simp [cut,spec_mul,tr_spec,ite_mul]
lemma cut_orth (h : X.IsHermitian) (I J : Finset d) (e : Disjoint I J) :
    cut h I * cut h J = 0 := by
  unfold cut
  rw [spec_mul]
  have z : (fun i => (if i ∈ I then (1:ℝ) else 0) * (if i ∈ J then 1 else 0)) = 0 := by
    funext i
    by_cases hi : i ∈ I
    · simp [hi,disjoint_left.mp e hi]
    · simp [hi]
  rw [z]
  simp [spec,diagR,Function.comp_def]

lemma select (h : X.IsHermitian) (hk : k ≤ Fintype.card d) :
    ∃ P Q : Mat d K, Proj P ∧ Proj Q ∧ P * Q = 0 ∧ tr P + tr Q = k ∧
      ky h k = tr (P*X) - tr (Q*X) ∧ (0 ≤ tr (Q*X) → tr Q = 0) := by
  let I := tops (fun i => |h.eigenvalues i|) hk
  let J := I.filter fun i => ¬ h.eigenvalues i < 0
  let L := I.filter fun i => h.eigenvalues i < 0
  refine ⟨cut h J,cut h L,cut_proj ..,cut_proj ..,cut_orth _ _ _
    (disjoint_left.mpr fun i a b => (mem_filter.mp a).2 (mem_filter.mp b).2),?_⟩
  rw [cut_tr,cut_tr,cut_score,cut_score]
  refine ⟨?_,?_,?_⟩
  · rw [← Nat.cast_add, Nat.add_comm,card_filter_add_card_filter_not,size]
  · rw [ky,fan_eq _ hk]
    unfold J L
    rw [sum_filter,sum_filter,← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by
      by_cases e : h.eigenvalues i < 0
      · simp [e,abs_of_neg e]
      · simp [e,abs_of_nonneg (le_of_not_gt e)]
  · intro g
    by_cases l : L.Nonempty
    · exact False.elim ((sum_neg (fun i hi => (mem_filter.mp hi).2) l).not_ge g)
    · simp [not_nonempty_iff_eq_empty.mp l]

lemma select_neg (h : X.IsHermitian) (hk : k ≤ Fintype.card d) :
    ∃ Q : Mat d K, Proj Q ∧ tr Q ≤ k ∧ negative h k = -tr (Q*X) ∧
      ∃ J : Mat d K, X * Q * J = Q := by
  let I := tops (fun i => max (-h.eigenvalues i) 0) hk
  let L := I.filter fun i => h.eigenvalues i < 0
  refine ⟨cut h L,cut_proj ..,?_⟩
  rw [cut_tr,cut_score,negative,fan_eq _ hk]
  constructor
  · exact_mod_cast (card_filter_le _ _).trans_eq (size _ hk)
  constructor
  · unfold L
    rw [sum_filter,← sum_neg_distrib]
    exact sum_congr rfl fun i _ => by split <;> simp <;> grind
  · refine ⟨spec h.eigenvectorUnitary (fun i => (h.eigenvalues i)⁻¹),?_⟩
    conv_lhs => lhs; lhs; rw [spectral h]
    unfold cut
    rw [spec_mul,spec_mul]
    congr 1
    funext i
    by_cases a : i ∈ L
    · simp [a,(show h.eigenvalues i < 0 from (mem_filter.mp a).2).ne]
    · simp [a]
