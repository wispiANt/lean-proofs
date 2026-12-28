module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Tactic

@[expose] public section

universe u v w

/-! Lemma 24, frame: functions on the `A`-subsets of a finite set `I`, the spaces `𝓥`, and the scalars of an operator that is
symmetric and triangular. -/
open Finset
open scoped BigOperators InnerProductSpace
set_option linter.unusedSectionVars false

namespace Last.Lev

/-- A stable name for the proof used by the real expectation instance. -/
theorem averagingCharZero : CharZero ℝ := inferInstance

/-- The usual finite real expectation with its characteristic-zero proof named explicitly. -/
noncomputable abbrev realExpect {ι : Type u} (s : Finset ι) (f : ι → ℝ) : ℝ :=
  @Finset.expect ι ℝ _ (@Algebra.toModule NNRat ℝ _ _
    (@DivisionSemiring.toNNRatAlgebra ℝ _ averagingCharZero)) s f

variable {α : Type u} [decAlpha : DecidableEq α] (I : Finset α)

/-- functions on the `A`-subsets of `I` -/
abbrev E (A : ℕ) := EuclideanSpace ℝ (powersetCard A I)

/-- Specify the Euclidean exponent by a natural cast so that the
restriction map has the same kernel representation when copied. -/
abbrev restrictionExponent : ENNReal := (2 : ℕ)

/-- restriction to the `A`-subsets -/
def res (A : ℕ) : (Finset α → ℝ) →ₗ[ℝ] E I A where
  toFun g := WithLp.toLp restrictionExponent fun X => g X.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- extension by zero -/
def ext (A : ℕ) : E I A →ₗ[ℝ] (Finset α → ℝ) where
  toFun g X := if h : X ∈ powersetCard A I then g ⟨X, h⟩ else 0
  map_add' f g := by funext X; change _ = (dite _ _ _ : ℝ) + dite _ _ _; split <;> simp
  map_smul' c g := by funext X; change _ = c * (dite _ _ _ : ℝ); split <;> simp

variable {I} {A B j : ℕ}

@[simp] theorem res_apply (g : Finset α → ℝ) (X : powersetCard A I) : res I A g X = g X.1 := rfl
theorem ext_apply (g : E I A) {X : Finset α} (h : X ∈ powersetCard A I) : ext I A g X = g ⟨X, h⟩ := by
  change (if h : X ∈ powersetCard A I then g ⟨X, h⟩ else 0) = _; rw [dite_eq_left h]
@[simp] theorem res_ext (g : E I A) : res I A (ext I A g) = g := by
  ext X; rw [res_apply, ext_apply g X.2]
theorem ext_res (g : Finset α → ℝ) {X : Finset α} (h : X ∈ powersetCard A I) : ext I A (res I A g) X = g X := by
  rw [ext_apply _ h]; rfl
theorem res_congr {f g : Finset α → ℝ} (h : ∀ X ∈ powersetCard A I, f X = g X) : res I A f = res I A g := by
  ext X; exact h X.1 X.2

theorem inner_res (f g : Finset α → ℝ) : ⟪res I A f, res I A g⟫_ℝ = ∑ X ∈ powersetCard A I, f X * g X := by
  rw [PiLp.inner_apply, ← sum_coe_sort (powersetCard A I) fun X => f X * g X]
  exact sum_congr rfl fun X _ => by simp [mul_comm]

/-- `X ↦ 1_{J ⊂ X}` -/
def sub (J : Finset α) : Finset α → ℝ := fun X => if J ⊆ X then 1 else 0

variable (I A) in
/-- the span of the functions `1_{J ⊂ X}` with `|J| < j`; the paper's `𝓥_j` is `V I A (j + 1)` -/
def V (j : ℕ) : Submodule ℝ (E I A) := Submodule.span ℝ ((fun J => res I A (sub J)) '' {J | J ⊆ I ∧ J.card < j})

theorem sub_mem {J : Finset α} (h : J ⊆ I) (hj : J.card < j) : res I A (sub J) ∈ V I A j :=
  Submodule.subset_span ⟨J, ⟨h, hj⟩, rfl⟩

theorem V_mono {i j : ℕ} (h : i ≤ j) : V I A i ≤ V I A j :=
  Submodule.span_mono (Set.image_mono fun _ hJ => ⟨hJ.1, hJ.2.trans_le h⟩)

theorem V_zero : V I A 0 = ⊥ := by
  unfold V; rw [Submodule.span_eq_bot]; rintro _ ⟨J, ⟨_, h⟩, _⟩; omega

theorem V_top : V I A (A + 1) = ⊤ := by
  rw [eq_top_iff]; intro g _
  have h : g = ∑ Y : powersetCard A I, g Y • res I A (sub Y.1) := by
    ext X
    rw [WithLp.ofLp_sum, Finset.sum_apply, sum_eq_single X]
    · simp [sub]
    · intro Y _ hY
      have h1 := mem_powersetCard.mp X.2; have h2 := mem_powersetCard.mp Y.2
      have : ¬ Y.1 ⊆ X.1 := fun h => hY (Subtype.ext (eq_of_subset_of_card_le h (by omega)))
      simp [sub, this]
    · simp
  rw [h]
  refine Submodule.sum_mem _ fun Y _ => Submodule.smul_mem _ _ (sub_mem (mem_powersetCard.mp Y.2).1 ?_)
  have := (mem_powersetCard.mp Y.2).2; omega

variable (I A) in
/-- the level `𝓛_j` -/
noncomputable def L (j : ℕ) : Submodule ℝ (E I A) := V I A (j + 1) ⊓ (V I A j)ᗮ

variable (I A) in
/-- the projection onto `𝓛_j` -/
noncomputable def pr (j : ℕ) : E I A →ₗ[ℝ] E I A := (V I A (j + 1)).starProjection.toLinearMap - (V I A j).starProjection.toLinearMap

theorem pr_apply (x : E I A) : pr I A j x = (V I A (j + 1)).starProjection x - (V I A j).starProjection x := rfl

theorem pr_mem (x : E I A) : pr I A j x ∈ L I A j := by
  have h1 := Submodule.starProjection_apply_mem (V I A (j + 1)) x
  have h2 := Submodule.starProjection_apply_mem (V I A j) x
  refine ⟨Submodule.sub_mem _ h1 (V_mono j.le_succ h2), ?_⟩
  have h3 := Submodule.sub_starProjection_mem_orthogonal (K := V I A (j + 1)) x
  have h4 := Submodule.sub_starProjection_mem_orthogonal (K := V I A j) x
  have h5 := Submodule.orthogonal_le (V_mono (I := I) (A := A) j.le_succ) h3
  have := Submodule.sub_mem _ h4 h5
  rwa [show x - (V I A j).starProjection x - (x - (V I A (j + 1)).starProjection x) = pr I A j x by rw [pr_apply]; abel] at this

theorem pr_sum (x : E I A) : ∑ j ∈ range (A + 1), pr I A j x = x := by
  simp only [pr_apply]
  rw [sum_range_sub fun j => (V I A j).starProjection x, V_top, V_zero, Submodule.starProjection_eq_self_iff.mpr Submodule.mem_top]; simp

theorem L_orth {i j : ℕ} (h : i ≠ j) {x y : E I A} (hx : x ∈ L I A i) (hy : y ∈ L I A j) : ⟪x, y⟫_ℝ = 0 := by
  rcases lt_or_gt_of_ne h with h | h
  · exact Submodule.inner_right_of_mem_orthogonal (V_mono h hx.1) hy.2
  · exact Submodule.inner_left_of_mem_orthogonal (V_mono h hy.1) hx.2

theorem pr_symm (x y : E I A) : ⟪pr I A j x, y⟫_ℝ = ⟪x, pr I A j y⟫_ℝ := by
  rw [pr_apply, pr_apply, inner_sub_left, inner_sub_right, Submodule.inner_starProjection_left_eq_right,
    Submodule.inner_starProjection_left_eq_right]

/-- the projection is the identity on its level and zero on the others -/
theorem pr_of_mem {i j : ℕ} {x : E I A} (hx : x ∈ L I A i) : pr I A j x = if i = j then x else 0 := by
  split
  · next h =>
    subst h
    rw [pr_apply, Submodule.starProjection_eq_self_iff.mpr hx.1, (Submodule.starProjection_apply_eq_zero_iff (V I A i)).mpr hx.2, sub_zero]
  · next h =>
    have := L_orth h hx (pr_mem (j := j) (pr I A j x))
    rw [← pr_symm, ← pr_symm] at this
    have h2 := L_orth h hx (pr_mem (j := j) x)
    rw [← inner_self_eq_zero (𝕜 := ℝ), pr_symm]; exact L_orth h hx (pr_mem _)

/-- an operator that is symmetric and triangular is a scalar on every level -/
theorem scalar {T : E I A →ₗ[ℝ] E I A} (hT : T.IsSymmetric) {μ : ℕ → ℝ}
    (h : ∀ J ⊆ I, T (res I A (sub J)) - μ J.card • res I A (sub J) ∈ V I A J.card) {x : E I A} (hx : x ∈ L I A j) :
    T x = μ j • x := by
  have inv : ∀ i, ∀ y ∈ V I A i, T y ∈ V I A i := fun i y hy => by
    refine Submodule.span_induction (p := fun y _ => T y ∈ V I A i) ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨J, ⟨h1, h2⟩, rfl⟩
      have := Submodule.add_mem _ (V_mono h2.le (h J h1)) (Submodule.smul_mem _ (μ J.card) (sub_mem (A := A) h1 h2))
      rwa [sub_add_cancel] at this
    · rw [map_zero]; exact Submodule.zero_mem _
    · intro a b _ _ ha hb; rw [map_add]; exact Submodule.add_mem _ ha hb
    · intro c a _ ha; rw [map_smul]; exact Submodule.smul_mem _ _ ha
  have tri : ∀ y ∈ V I A (j + 1), T y - μ j • y ∈ V I A j := fun y hy => by
    refine Submodule.span_induction (p := fun y _ => T y - μ j • y ∈ V I A j) ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨J, ⟨h1, h2⟩, rfl⟩
      rcases (Nat.lt_succ_iff.mp h2).eq_or_lt with h3 | h3
      · rw [← h3]; exact h J h1
      · exact Submodule.sub_mem _ (inv _ _ (sub_mem h1 h3)) (Submodule.smul_mem _ _ (sub_mem h1 h3))
    · simp
    · intro a b _ _ ha hb
      have := Submodule.add_mem _ ha hb
      rwa [show T a - μ j • a + (T b - μ j • b) = T (a + b) - μ j • (a + b) by rw [map_add, smul_add]; abel] at this
    · intro c a _ ha
      have := Submodule.smul_mem _ c ha
      rwa [show c • (T a - μ j • a) = T (c • a) - μ j • (c • a) by rw [map_smul, smul_sub, smul_comm]] at this
  have h1 := tri x hx.1
  have h2 : T x - μ j • x ∈ (V I A j)ᗮ := by
    rw [Submodule.mem_orthogonal]; intro y hy
    rw [inner_sub_right, inner_smul_right, ← hT y x, Submodule.inner_right_of_mem_orthogonal (inv j y hy) hx.2,
      Submodule.inner_right_of_mem_orthogonal hy hx.2, mul_zero, sub_zero]
  have h3 := Submodule.inner_right_of_mem_orthogonal h1 h2
  exact sub_eq_zero.mp (inner_self_eq_zero.mp h3)

theorem norm_split (x : E I A) : ‖x‖ ^ 2 = ∑ j ∈ range (A + 1), ‖pr I A j x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  conv_lhs => rw [← pr_sum x, inner_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_inner, ← real_inner_self_eq_norm_sq]
  rw [sum_eq_single j (fun i _ hi => L_orth hi (pr_mem x) (pr_mem x)) (by simp_all)]

end Last.Lev
