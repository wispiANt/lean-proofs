module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section

noncomputable section
namespace Bourin
open Matrix Complex
open scoped ComplexConjugate Matrix
set_option maxHeartbeats 800000

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
variable {n : ℕ}

def D (a : Fin n → ℝ) : Mat n := diagonal (fun i => (a i : ℂ))

@[simp] lemma dl (a : Fin n → ℝ) (M : Mat n) (i j) :
    (D a * M) i j = a i * M i j := diagonal_mul _ _ _ _
@[simp] lemma dr (a : Fin n → ℝ) (M : Mat n) (i j) :
    (M * D a) i j = M i j * a j := mul_diagonal _ _ _ _
@[simp] lemma ds (a : Fin n → ℝ) : (D a)ᴴ = D a := by
  ext i j
  by_cases h : i = j <;> simp [D,h,Ne.symm]

def mass (M : Mat n) (j : Fin n) : ℝ := ∑ i, normSq (M i j)
def total (M : Mat n) := ∑ j, mass M j

lemma mass_nn (M : Mat n) (j) : 0 ≤ mass M j :=
  Finset.sum_nonneg fun _ _ => normSq_nonneg _

lemma gram (M : Mat n) (j) : (Mᴴ * M) j j = (mass M j : ℂ) := by
  simp [mass, Matrix.mul_apply, normSq_eq_conj_mul_self]

lemma mass_zero {M : Mat n} {j} (h : mass M j = 0) (i) : M i j = 0 := by
  apply normSq_eq_zero.mp
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => normSq_nonneg (M i j))).mp h i
    (Finset.mem_univ _)

def Frame (U : Mat n) : Prop := ∀ M : Mat n, ∀ j, mass (Uᴴ * M) j ≤ mass M j

lemma Frame.col {U : Mat n} (h : Frame U) (j) : mass U j ≤ 1 := by
  have t : normSq ((Uᴴ * U) j j) ≤ mass U j :=
    (Finset.single_le_sum (f := fun i => normSq ((Uᴴ * U) i j))
      (fun i _ => normSq_nonneg _) (Finset.mem_univ j)).trans (h U j)
  rw [gram,normSq_ofReal] at t
  nlinarith

lemma frame_of_gram {U : Mat n} {s : Fin n → ℝ} (g : Uᴴ * U = D s)
    (b : ∀ i, s i ≤ 1) : Frame U := by
  intro M j
  let T := Uᴴ * M
  have h : mass (U*T) j ≤ mass T j := by
    have e : ((mass (U*T) j : ℂ)) = ∑ i, (s i : ℂ) * ↑(normSq (T i j)) := by
      rw [← gram, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, g]
      rw [Matrix.mul_apply]
      simp only [conjTranspose_apply, star_def, normSq_eq_conj_mul_self]
      apply Finset.sum_congr rfl
      intro i _
      rw [dl]
      ring
    apply_fun Complex.re at e
    simp only [ofReal_re,re_sum,← ofReal_mul] at e
    rw [e]
    exact Finset.sum_le_sum fun i _ => mul_le_of_le_one_left (normSq_nonneg _) (b i)
  have aux : mass (M-U*T) j = mass M j - mass T j - (mass T j - mass (U*T) j) := by
    apply Complex.ofReal_injective
    rw [ofReal_sub,ofReal_sub,ofReal_sub,← gram,← gram,← gram,← gram]
    have p : Mᴴ * (U*T) = Tᴴ*T := by simp [T, Matrix.mul_assoc]
    have q : (U*T)ᴴ*M = Tᴴ*T := by rw [conjTranspose_mul,Matrix.mul_assoc]
    rw [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub,Matrix.mul_sub,p,q]
    simp
  change mass T j ≤ _
  linarith [mass_nn (M-U*T) j]

lemma frame_one {U : Mat n} (h : Uᴴ * U = 1) : Frame U := by
  apply frame_of_gram (s := fun _ => 1)
  · simpa [D] using h
  · exact fun _ => le_rfl

def test (R S A : Mat n) : ℝ := ∑ l, ((Rᴴ * A * S) l l).re

lemma test_add (R S A B : Mat n) : test R S (A+B) = test R S A + test R S B := by
  simp [test,Matrix.mul_add,Matrix.add_mul,Finset.sum_add_distrib]

lemma test_scale (R S A : Mat n) (c : ℝ) : test R S (c • A) = c * test R S A := by
  change test R S ((c : ℂ) • A) = _
  simp [test,Finset.mul_sum]

def scores (k : ℕ) (A : Mat n) : Set ℝ :=
  {y | ∃ R S, Frame R ∧ Frame S ∧ total R ≤ k ∧ total S ≤ k ∧ y = test R S A}

/-- Variational Ky Fan norm, with the singular-value formula `ky_formula` (KyFan.lean). -/
def ky (k : ℕ) (A : Mat n) := sSup (scores k A)

lemma scores_zero (A : Mat n) (k : ℕ) : 0 ∈ scores k A := by
  have f : Frame (0 : Mat n) := by
    intro M j
    simpa [mass] using mass_nn M j
  exact ⟨0,0,f,f,by simp [total,mass],by simp [total,mass],by simp [test]⟩

lemma ky_le {A : Mat n} {k : ℕ} {y : ℝ}
    (h : ∀ R S, Frame R → Frame S → total R ≤ k → total S ≤ k → test R S A ≤ y) :
    ky k A ≤ y := by
  apply csSup_le ⟨0,scores_zero A k⟩
  rintro _ ⟨R,S,r,s,u,v,rfl⟩
  exact h R S r s u v

/-- A two-sided singular expansion. A zero singular value needs no left vector. -/
structure Expansion (A U V : Mat n) (s : Fin n → ℝ) : Prop where
  left : Frame U
  right : Frame V
  nn : ∀ i, 0 ≤ s i
  eq : A = U * D s * Vᴴ

lemma young (z w : ℂ) (a b : ℝ) (ha : 0 < a) (hab : a*b = 1) :
    2 * (conj z * w).re ≤ a * normSq z + b * normSq w := by
  apply le_of_mul_le_mul_left _ ha
  simp only [normSq_apply,mul_re,conj_re,conj_im]
  nlinarith [sq_nonneg (a*z.re-w.re),sq_nonneg (a*z.im-w.im),
    congrArg (fun t : ℝ => t*(w.re*w.re+w.im*w.im)) hab]

/-- Split the singular coefficients at t. The free Young weights apply only
to the excess and will be reversed for the other expansion. -/
theorem split {A U V : Mat n} {s} (h : Expansion A U V s)
    (R S : Mat n) (t a b : ℝ) (ht : 0 ≤ t) (ha : 0 < a) (hab : a*b = 1) :
    2 * test R S A ≤ t * (total R + total S) +
    ∑ j, max (s j - t) 0 * (a * mass (Rᴴ * U) j + b * mass (Sᴴ * V) j) := by
  let C := Uᴴ * R
  let E := Vᴴ * S
  have fmt : test R S A = ∑ l, ∑ j, s j * (conj (C j l) * E j l).re := by
    have eq : Rᴴ * A * S = Cᴴ * D s * E := by
      rw [h.eq]
      simp [C,E,Matrix.mul_assoc]
    unfold test
    rw [eq]
    apply Finset.sum_congr rfl
    intro l _
    rw [Matrix.mul_apply, re_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [dr,conjTranspose_apply,star_def]
    simp [mul_re,mul_im]
    ring
  have b₁ : total C ≤ total R := Finset.sum_le_sum fun l _ => h.left R l
  have b₂ : total E ≤ total S := Finset.sum_le_sum fun l _ => h.right S l
  rw [fmt]
  apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left (add_le_add b₁ b₂) ht) le_rfl)
  have e₁ : Rᴴ*U = Cᴴ := by simp [C]
  have e₂ : Sᴴ*V = Eᴴ := by simp [E]
  rw [e₁,e₂]
  conv_rhs =>
    arg 2
    simp only [mass,conjTranspose_apply,star_def,normSq_conj,Finset.mul_sum,
      ← Finset.sum_add_distrib]
    rw [Finset.sum_comm]
  conv_rhs =>
    arg 1
    simp only [total,mass,Finset.mul_sum,← Finset.sum_add_distrib]
  rw [← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro l _
  rw [← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have m := mul_le_mul_of_nonneg_left (young (C j l) (E j l) a b ha hab)
    (le_max_right (s j-t) 0)
  have u := young (C j l) (E j l) 1 1 one_pos (by norm_num)
  rcases le_total (s j) t with e|e
  · rw [max_eq_right (sub_nonpos.mpr e)]
    nlinarith [mul_le_mul_of_nonneg_left u (h.nn j),normSq_nonneg (C j l),normSq_nonneg (E j l)]
  · rw [max_eq_left (sub_nonneg.mpr e)] at m ⊢
    nlinarith [mul_le_mul_of_nonneg_left u ht]

/-- The singular values indexed by the eigenbasis of the right Gram matrix. -/
def singular (A : Mat n) (i : Fin n) :=
  Real.sqrt ((isHermitian_conjTranspose_mul_self A).eigenvalues i)

lemma normalize {A W : Mat n} {s : Fin n → ℝ}
    (unit : W * Wᴴ = 1) (diag : Wᴴ * (Aᴴ*A) * W = D (fun i => s i ^ 2))
    (nn : ∀ i, 0 ≤ s i) (fw : Frame W) :
    ∃ U, Expansion A U W s ∧ Uᴴ * A * W = D s := by
  let T := A * W
  have g : Tᴴ*T = D (fun i => s i^2) := by
    simpa [T,Matrix.mul_assoc] using diag
  let d := D fun i => (s i)⁻¹
  let U := T * d
  have u : Uᴴ*T = D s := by
    unfold U d
    rw [conjTranspose_mul,ds,Matrix.mul_assoc,g]
    ext i j
    rw [dl]
    by_cases e : i = j
    · subst j
      simp [D]
      by_cases z : s i = 0
      · simp [z]
      field_simp
    · simp [D,e]
  have f : Frame U := by
    apply frame_of_gram (s := fun i => s i * (s i)⁻¹)
    · change Uᴴ*(T*d) = _
      rw [← Matrix.mul_assoc,u]
      simp [D,d,diagonal_mul_diagonal]
    · intro i
      by_cases e : s i = 0 <;> simp [e]
  have recov : U * D s = T := by
    ext i j
    rw [dr]
    unfold U d
    rw [dr]
    by_cases e : s j = 0
    · have z : mass T j = 0 := by
        apply Complex.ofReal_injective
        rw [← gram,g]
        simp [D,e]
      simp [mass_zero z i]
    · push_cast
      rw [mul_assoc,inv_mul_cancel₀ (ofReal_ne_zero.mpr e),mul_one]
  exact ⟨U,⟨f,fw,nn,by rw [recov]; unfold T; rw [Matrix.mul_assoc,unit,Matrix.mul_one]⟩,
    by rw [Matrix.mul_assoc]; exact u⟩

open scoped ComplexOrder in
theorem paired (A B : Mat n) (eq : B * Bᴴ = Aᴴ*A) :
    ∃ U V W, Expansion A V W (singular A) ∧ Expansion B W U (singular A) ∧
      Vᴴ * A * W = D (singular A) := by
  let h := isHermitian_conjTranspose_mul_self A
  let W : Mat n := h.eigenvectorUnitary
  have unit : W * Wᴴ = 1 := h.eigenvectorUnitary.property.2
  have fw : Frame W := frame_one h.eigenvectorUnitary.property.1
  have nn : ∀ i, 0 ≤ singular A i := fun _ => Real.sqrt_nonneg _
  have diag : Wᴴ * (Aᴴ*A) * W = D (fun i => singular A i ^ 2) := by
    have sq : ∀ i, singular A i ^ 2 = h.eigenvalues i :=
      fun i => Real.sq_sqrt ((posSemidef_conjTranspose_mul_self A).eigenvalues_nonneg i)
    simp_rw [sq]
    have e := h.conjStarAlgAut_star_eigenvectorUnitary
    simp only [Unitary.conjStarAlgAut_star_apply,Matrix.mul_assoc] at e
    simp only [Matrix.mul_assoc]
    exact e
  obtain ⟨V,v,e⟩ := normalize unit diag nn fw
  obtain ⟨U,u,_⟩ := normalize (A := Bᴴ) unit
    (by rw [conjTranspose_conjTranspose,eq]; exact diag) nn fw
  refine ⟨U,V,W,v,⟨fw,u.left,nn,?_⟩,e⟩
  simpa [Matrix.mul_assoc] using congrArg Matrix.conjTranspose u.eq
