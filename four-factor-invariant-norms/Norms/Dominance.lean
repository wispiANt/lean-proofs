module

public import Norms.KyFan

@[expose] public section

/-! Ky Fan dominance, adapted from weighted-freewan-hayajneh in wispiANt/lean-proofs to Hermitian
matrices over either field, including zero and singular matrices. -/
open Matrix Finset Zhang
open scoped MatrixOrder ComplexOrder
namespace Recht.Two
noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
variable {d m K : Type*} [Fintype d] [DecidableEq d] [Fintype m] [DecidableEq m] [RCLike K]
variable {X Y P Q R : Mat d K} {k : ℕ}
lemma abel {x y w : ℕ → ℝ} {k : ℕ}
    (hw : ∀ i < k, 0 ≤ w i) (hm : ∀ i j, i ≤ j → j < k → w j ≤ w i)
    (h : ∀ l ≤ k, pref l x ≤ pref l y) :
    pref k (fun i => w i * x i) ≤ pref k (fun i => w i * y i) := by
  induction k generalizing w with
  | zero => simp [pref]
  | succ k ih =>
    have q := ih (w := fun i => w i - w k)
      (fun i hi => sub_nonneg.mpr (hm i k hi.le (by omega)))
      (fun i j h₁ h₂ => sub_le_sub (hm i j h₁ (by omega)) le_rfl)
      (fun l hl => h l (by omega))
    have e (a : ℕ → ℝ) : pref (k+1) (fun i => w i * a i) =
        pref k (fun i => (w i - w k) * a i) + w k * pref (k+1) a := by
      simp only [pref,sum_range_succ,sub_mul,sum_sub_distrib,← mul_sum]
      ring
    rw [e,e y]
    exact add_le_add q (mul_le_mul_of_nonneg_left (h _ le_rfl) (hw k (by omega)))

structure Invariant (N : Mat d K → ℝ) : Prop where
  nn : ∀ X, 0 ≤ N X
  hom : ∀ c : ℝ, 0 < c → ∀ X, N (c • X) = c * N X
  add : ∀ X Y, N (X+Y) ≤ N X + N Y
  invariant : ∀ (U V : Mat d K), U ∈ unitaryGroup d K → V ∈ unitaryGroup d K →
    ∀ X, N (U * X * V) = N X

-- Adapted from bourin-monotone-pair in wispiANt/lean-proofs for arbitrary finite index types.
structure Sublinear (N : (d → ℝ) → ℝ) : Prop where
  nn : ∀ x, 0 ≤ N x
  hom : ∀ c : ℝ, 0 < c → ∀ x, N (c • x) = c * N x
  add : ∀ x y, N (x+y) ≤ N x + N y

lemma functional {N : (d → ℝ) → ℝ} (g : Sublinear N) (x : d → ℝ) (hx : x ≠ 0) :
    ∃ w : d → ℝ, (∑ i, w i * x i) = N x ∧ ∀ y, (∑ i, w i * y i) ≤ N y := by
  let f : (d → ℝ) →ₗ.[ℝ] ℝ := LinearPMap.mkSpanSingleton x (N x) hx
  obtain ⟨φ,e,b⟩ := exists_extension_of_le_sublinear f N g.hom g.add (by
    rintro ⟨z,hz⟩
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hz
    rw [LinearPMap.mkSpanSingleton'_apply,smul_eq_mul]
    rcases le_or_gt c 0 with h|h
    · exact (mul_nonpos_of_nonpos_of_nonneg h (g.nn x)).trans (g.nn _)
    · exact (g.hom c h x).ge)
  let w := fun i => φ (Pi.single i 1)
  have form (y : d → ℝ) : (∑ i, w i * y i) = φ y := by
    have h : (∑ i, y i • (Pi.single i 1 : d → ℝ)) = y := by
      ext j
      simp [Finset.sum_apply,Pi.single_apply]
    conv => rhs; rw [← h,map_sum]
    simp [w,mul_comm]
  refine ⟨w,?_,fun y => (form y).le.trans (b y)⟩
  rw [form,← f.domain.coe_mk x (Submodule.mem_span_singleton_self _),e]
  exact LinearPMap.mkSpanSingleton_apply ℝ ℝ hx (N x)

variable {N : Mat d K → ℝ}

lemma Invariant.sublinear (g : Invariant N) : Sublinear (N ∘ diagR) := by
  refine ⟨fun x => g.nn _,?_,?_⟩
  · intro c hc x
    have e : diagR (K := K) (c • x) = c • diagR x := by
      unfold diagR
      rw [← diagonal_smul]
      congr 1
      ext i
      simp [RCLike.real_smul_eq_coe_mul]
    simp only [Function.comp_apply,e,g.hom c hc]
  · intro x y
    have e : diagR (K := K) (x+y) = diagR x + diagR y := by simp [diagR,diagonal_add,Function.comp_def]
    simpa only [Function.comp_apply,e] using g.add (diagR x) (diagR y)

lemma Invariant.sign (g : Invariant N) (w x : d → ℝ) :
    N (diagR fun i => if 0 ≤ w i then x i else -x i) = N (diagR x) := by
  let U := diagonal fun i => if 0 ≤ w i then (1 : K) else -1
  have u : Uᴴ * U = 1 := by
    unfold U
    rw [diagonal_conjTranspose,diagonal_mul_diagonal,← diagonal_one]
    congr 1
    funext i
    by_cases e : 0 ≤ w i <;> simp [e]
  have e : diagR (K := K) (fun i => if 0 ≤ w i then x i else -x i) = U * diagR x * 1 := by
    unfold U diagR
    rw [Matrix.mul_one,diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases e : 0 ≤ w i <;> simp [e]
  rw [e]
  exact g.invariant _ _ (mem_unitaryGroup_iff'.mpr u) (one_mem _) _

omit [DecidableEq d] in
lemma ordered_dot (r x : d → ℝ) :
    pref (Fintype.card d) (fun i => desc r i * seq r x i) = ∑ i, r i * x i := by
  rw [← full r (fun i => r i * x i)]
  apply sum_congr rfl
  intro i hi
  simp only [desc,seq,dite_eq_left (mem_range.mp hi)]

lemma Invariant.diag (g : Invariant N) (h : X.IsHermitian) (σ : Equiv.Perm d) :
    N (diagR (h.eigenvalues ∘ σ)) = N X := by
  let M := h.eigenvectorUnitary.val
  have m : Mᴴ * M = 1 := h.eigenvectorUnitary.property.1
  have a : Mᴴ * X * M = diagR h.eigenvalues := by
    simpa only [M,diagR,Unitary.conjStarAlgAut_apply,Unitary.coe_star,star_star,star_eq_conjTranspose,
      conjTranspose_conjTranspose] using h.conjStarAlgAut_star_eigenvectorUnitary
  let U := M.submatrix id σ
  have u : Uᴴ * U = 1 := by
    unfold U
    rw [conjTranspose_submatrix,← submatrix_mul _ _ _ _ _ Function.bijective_id,m,
      submatrix_one _ σ.injective]
  have e : Uᴴ * X * U = diagR (h.eigenvalues ∘ σ) := by
    unfold U
    rw [conjTranspose_submatrix]
    conv => lhs; lhs; rhs; rw [← submatrix_id_id X]
    rw [← submatrix_mul _ _ _ _ _ Function.bijective_id,
      ← submatrix_mul _ _ _ _ _ Function.bijective_id,a,diagR,submatrix_diagonal _ _ σ.injective]
    rfl
  rw [← e]
  exact g.invariant _ _ (mem_unitaryGroup_iff.mpr (by
    rw [star_eq_conjTranspose,conjTranspose_conjTranspose]; exact u))
    (mem_unitaryGroup_iff'.mpr u) _

lemma Invariant.abs (g : Invariant N) (h : X.IsHermitian) (σ : Equiv.Perm d) :
    N (diagR ((fun i => |h.eigenvalues i|) ∘ σ)) = N X := by
  let f := h.eigenvalues ∘ σ
  have e : ((fun i => |h.eigenvalues i|) ∘ σ) =
      fun i => if 0 ≤ f i then f i else -f i := by
    funext i; change |f i| = _; split; exact abs_of_nonneg (by assumption); exact abs_of_neg (by grind)
  rw [e,g.sign]
  exact g.diag h σ

lemma any_prefix (x r : d → ℝ) (nn : ∀ i, 0 ≤ x i) (hk : k ≤ Fintype.card d) :
    pref k (seq r x) ≤ fan x k := by
  rw [prefix_eq r hk,fan_eq _ hk]
  let I := tops r hk
  have h := (best x hk).weight (w := fun i => if i ∈ I then 1 else 0)
    (by intro i; split <;> simp) (by intro i; split <;> simp) nn (by simp [I])
  simpa [I,ite_mul,← sum_filter] using h

theorem dominance (g : Invariant N) (a : X.IsHermitian) (b : Y.IsHermitian)
    (h : ∀ k, ky a k ≤ ky b k) : N X ≤ N Y := by
  let x := fun i => |a.eigenvalues i|
  let z := fun i => |b.eigenvalues i|
  have ax : N (diagR x) = N X := g.abs a (Equiv.refl _)
  rw [← ax]
  by_cases ne : x = 0
  · have t := g.hom 2 (by norm_num) 0
    simp at t
    rw [ne,show diagR (0 : d → ℝ) = (0 : Mat d K) by simp [diagR,Function.comp_def]]
    linarith [g.nn Y]
  obtain ⟨w,eq,bnd⟩ := functional g.sublinear x ne
  let r := fun i => |w i|
  let σ := (order r).symm.trans (order z)
  let y := z ∘ σ
  have ord : seq r y = desc z := by funext i; simp [seq,desc,y,σ]
  have l := abel (w := desc r) (x := seq r x) (y := seq r y) (k := Fintype.card d)
    (fun i hi => by simp only [desc,seq,dite_eq_left hi,r]; exact abs_nonneg _)
    (desc_mono r) (fun j hj => by
      rw [ord]
      have e := (any_prefix x r (fun i => abs_nonneg _) hj).trans (h j)
      simpa only [ky,fan,min_eq_left hj] using e)
  rw [ordered_dot,ordered_dot] at l
  change _ = N (diagR x) at eq
  rw [← eq]
  refine le_trans (sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _)) (l.trans ?_)
  have q := bnd (fun i => if 0 ≤ w i then y i else -y i)
  simp only [Function.comp_apply,g.sign] at q
  rw [show N (diagR y) = N Y from g.abs b σ] at q
  apply le_trans (le_of_eq ?_) q
  apply sum_congr rfl
  intro i _
  by_cases e : 0 ≤ w i
  · simp [r,e,abs_of_nonneg e]
  · simp [r,e,abs_of_neg (lt_of_not_ge e)]

variable {n : ℕ} {A : Fin n → Mat d K}

lemma Invariant.ofSeminorm (N : Seminorm K (Mat d K))
    (hN : ∀ U V : unitaryGroup d K, ∀ X, N (U.val * X * V.val) = N X) :
    Invariant (fun X => N X) := by
  refine ⟨apply_nonneg N,?_,map_add_le_add N,fun U V u v => hN ⟨U,u⟩ ⟨V,v⟩⟩
  intro c hc M
  rw [RCLike.real_smul_eq_coe_smul (K := K),map_smul_eq_mul,RCLike.norm_ofReal,abs_of_pos hc]

/-- Lai–Lim's other-norm question for two factors. The norm is taken after summation. -/
theorem recht_re (hn : 2 ≤ n) (ha : ∀ i, 0 ≤ A i)
    (N : Seminorm K (Mat d K))
    (hN : ∀ U V : unitaryGroup d K, ∀ X, N (U.val * X * V.val) = N X) :
    N (((n:ℝ) * ((n:ℝ) - 1))⁻¹ • F₂ A) ≤ N ((avg n • S A)^2) := by
  have g := Invariant.ofSeminorm N hN
  obtain ⟨c,e,f⟩ := averages hn A
  rw [e,f,g.hom _ c,g.hom _ c]
  exact mul_le_mul_of_nonneg_left (dominance g (th hn ha) (bh ha) (kyFan hn ha)) c.le
