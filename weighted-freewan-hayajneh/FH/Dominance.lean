module

public import FH.KyFan
public import Mathlib.Analysis.Convex.Cone.Extension

@[expose] public section

noncomputable section
namespace FH
open Matrix Finset Complex
open scoped Matrix
set_option maxHeartbeats 1200000
variable {n : Type} [Fintype n] [DecidableEq n]

/-- We only require the seminorm laws and two-sided unitary invariance. -/
structure Invariant (N : Sq n → ℝ) : Prop where
  nn : ∀ X, 0 ≤ N X
  hom : ∀ c : ℝ, 0 < c → ∀ X, N (c • X) = c * N X
  add : ∀ X Y, N (X+Y) ≤ N X + N Y
  invariant : ∀ (U V : Sq n), U ∈ unitaryGroup n ℂ → V ∈ unitaryGroup n ℂ →
    ∀ X, N (U * X * V) = N X

def diagR (x : n → ℝ) : Sq n := diagonal fun i => (x i : ℂ)

-- Adapted from Bourin.Dominance, for arbitrary finite index types.
structure Sublinear (N : (n → ℝ) → ℝ) : Prop where
  nn : ∀ x, 0 ≤ N x
  hom : ∀ c : ℝ, 0 < c → ∀ x, N (c • x) = c * N x
  add : ∀ x y, N (x+y) ≤ N x + N y

lemma support {N : (n → ℝ) → ℝ} (g : Sublinear N) (x : n → ℝ) (hx : x ≠ 0) :
    ∃ w : n → ℝ, (∑ i, w i * x i) = N x ∧ ∀ y, (∑ i, w i * y i) ≤ N y := by
  let f : (n → ℝ) →ₗ.[ℝ] ℝ := LinearPMap.mkSpanSingleton x (N x) hx
  obtain ⟨φ,e,b⟩ := exists_extension_of_le_sublinear f N g.hom g.add (by
    rintro ⟨z,hz⟩
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hz
    rw [LinearPMap.mkSpanSingleton'_apply,smul_eq_mul]
    rcases le_or_gt c 0 with h|h
    · exact (mul_nonpos_of_nonpos_of_nonneg h (g.nn x)).trans (g.nn _)
    · exact (g.hom c h x).ge)
  let w := fun i => φ (Pi.single i 1)
  have form (y : n → ℝ) : (∑ i, w i * y i) = φ y := by
    have h : (∑ i, y i • (Pi.single i 1 : n → ℝ)) = y := by
      ext j
      simp [Finset.sum_apply,Pi.single_apply]
    conv => rhs; rw [← h,map_sum]
    simp [w,mul_comm]
  refine ⟨w,?_,fun y => (form y).le.trans (b y)⟩
  rw [form,← f.domain.coe_mk x (show x ∈ f.domain from Submodule.mem_span_singleton_self _),e]
  exact LinearPMap.mkSpanSingleton'_apply_self _ _ _ _

variable {N : Sq n → ℝ}

lemma Invariant.sublinear (g : Invariant N) : Sublinear (N ∘ diagR) := by
  refine ⟨fun x => g.nn _,?_,?_⟩
  · intro c hc x
    have e : diagR (c • x) = c • diagR x := by
      unfold diagR
      rw [← diagonal_smul]
      congr 1
      ext i
      simp [Complex.real_smul]
    simp only [Function.comp_apply,e,g.hom c hc]
  · intro x y
    have e : diagR (x+y) = diagR x + diagR y := by simp [diagR,diagonal_add]
    simpa only [Function.comp_apply,e] using g.add (diagR x) (diagR y)

lemma Invariant.diag (g : Invariant N) (Y : PD n) (σ : Equiv.Perm n) :
    N (diagR (Y.ev ∘ σ)) = N Y.val := by
  let U := Y.basis.submatrix id σ
  have u : Iso U := by
    unfold U Iso
    rw [conjTranspose_submatrix,← submatrix_mul _ _ _ _ _ Function.bijective_id,Y.iso,
      submatrix_one _ σ.injective]
  have e : Uᴴ * Y.val * U = diagR (Y.ev ∘ σ) := by
    unfold U
    rw [conjTranspose_submatrix]
    conv => lhs; lhs; rhs; rw [← submatrix_id_id Y.val]
    rw [← submatrix_mul _ _ _ _ _ Function.bijective_id,
      ← submatrix_mul _ _ _ _ _ Function.bijective_id,Y.diag,submatrix_diagonal _ _ σ.injective]
    rfl
  rw [← e]
  exact g.invariant _ _ (mem_unitaryGroup_iff.mpr (by
    rw [star_eq_conjTranspose,conjTranspose_conjTranspose]; exact u))
    (mem_unitaryGroup_iff'.mpr u) _

lemma Invariant.sign (g : Invariant N) (w x : n → ℝ) :
    N (diagR fun i => if 0 ≤ w i then x i else -x i) = N (diagR x) := by
  let U := diagonal fun i => if 0 ≤ w i then (1:ℂ) else -1
  have u : Iso U := by
    unfold Iso U
    rw [diagonal_conjTranspose,diagonal_mul_diagonal,← diagonal_one]
    congr 1
    funext i
    by_cases e : 0 ≤ w i <;> simp [e]
  have e : diagR (fun i => if 0 ≤ w i then x i else -x i) = U * diagR x * 1 := by
    unfold U diagR
    rw [Matrix.mul_one,diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases e : 0 ≤ w i <;> simp [e]
  rw [e]
  exact g.invariant _ _ (mem_unitaryGroup_iff'.mpr u) (one_mem _) _

lemma any_prefix (A : PD n) (d : n → ℝ) {k : ℕ} (h : k ≤ Fintype.card n) :
    pref k (seq d A.ev) ≤ ky A k := by
  have l := variational A h (cols_iso (show Iso A.basis from A.iso) (pick d h))
  rw [← A.spectral,score,Matrix.mul_assoc,col_action _ A.iso,← Matrix.mul_assoc,
    show _ = (1 : Sq (Fin k)) from cols_iso A.iso (pick d h),Matrix.one_mul] at l
  rw [prefix_eq _ h,tops,sum_map]
  simpa using l

omit [DecidableEq n] in
lemma ordered_dot (d x : n → ℝ) :
    pref (Fintype.card n) (fun i => desc d i * seq d x i) = ∑ i, d i * x i := by
  rw [← full d (fun i => d i * x i)]
  apply sum_congr rfl
  intro i hi
  simp only [desc,seq,dif_pos (mem_range.mp hi)]

theorem dominance [Nonempty n] (g : Invariant N) (X Y : PD n)
    (h : ∀ k ≤ Fintype.card n, ky X k ≤ ky Y k) : N X.val ≤ N Y.val := by
  have ne : X.ev ≠ 0 := by
    obtain ⟨i⟩ := ‹Nonempty n›
    exact fun e => (X.positive i).ne' (congrFun e i)
  obtain ⟨w,eq,b⟩ := support g.sublinear X.ev ne
  let d := fun i => |w i|
  let σ := (order d).symm.trans (order Y.ev)
  let y := Y.ev ∘ σ
  have ord : seq d y = desc Y.ev := by
    funext i
    simp [seq,desc,y,σ]
  have l := abel (w := desc d) (x := seq d X.ev) (y := seq d y) (k := Fintype.card n)
    (fun i hi => by simp only [desc,seq,dif_pos hi,d]; exact abs_nonneg _)
    (desc_mono d) (fun j hj => by rw [ord]; exact (any_prefix X d hj).trans (h j hj))
  rw [ordered_dot,ordered_dot] at l
  change _ = N (diagR X.ev) at eq
  rw [← show N (diagR X.ev) = N X.val from g.diag X (Equiv.refl _),← eq]
  refine le_trans (sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (le_abs_self _) (X.positive i).le) (l.trans ?_)
  have q := b (fun i => if 0 ≤ w i then y i else -y i)
  simp only [Function.comp_apply,g.sign] at q
  rw [show N (diagR y) = N Y.val from g.diag Y σ] at q
  apply le_trans (le_of_eq ?_) q
  apply sum_congr rfl
  intro i _
  by_cases e : 0 ≤ w i
  · simp [d,y,e,abs_of_nonneg e]
  · simp [d,y,e,abs_of_neg (lt_of_not_ge e)]
end FH
