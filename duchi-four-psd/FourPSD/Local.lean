module

public import FourPSD.Average

@[expose] public section

noncomputable section
namespace Four

open ContinuousLinearMap InnerProductSpace
open scoped RealInnerProductSpace

/-- Normalized, real singular-path obstruction. -/
def Refute : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {A B C D : E →L[ℝ] E},
    A.IsPositive → B.IsPositive → C.IsPositive → D.IsPositive →
    ‖A‖ ≤ 4 → ‖B‖ ≤ 4 → ‖C‖ ≤ 4 → ‖D‖ ≤ 4 →
    4 * F A B C D < 927 + (‖A‖^4 + ‖B‖^4 + ‖C‖^4 + ‖D‖^4) / 4 →
    ∀ {x u p s y v q r : E},
    A x = u → B u = p → C p = s → D s = y →
    D y = v → C v = q → B q = r → A r = x →
    ⟪x, x⟫ = 1 → ⟪u, r⟫ = 1 → ⟪p, q⟫ = 1 → ⟪s, v⟫ = 1 → ⟪y, y⟫ = 1 →
    False

section Real
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
local notation "Op" => E →L[ℝ] E

private lemma scale_word {a : ℝ} (ha : 0 ≤ a) (A B C D : Op) :
    ‖(a • A) * (a • B) * (a • C) * (a • D)‖ = a^4 * ‖A * B * C * D‖ := by
  simp only [smul_mul_assoc, mul_smul_comm, norm_smul, Real.norm_eq_abs, abs_of_nonneg ha]
  ring

private lemma scale_F {a : ℝ} (ha : 0 ≤ a) (A B C D : Op) :
    F (a • A) (a • B) (a • C) (a • D) = a^4 * F A B C D := by
  simp only [F, scale_word ha, mul_add, ← mul_assoc]
  ring

variable [fd : FiniteDimensional ℝ E]
include fd

private lemma pure_word {A : Op} (hA : A.IsPositive) : ‖A*A*A*A‖ = ‖A‖^4 := by
  have h := IsSelfAdjoint.norm_pow_two_pow (x := A) hA.isSelfAdjoint 2
  simpa only [show 2 ^ 2 = (4 : ℕ) by decide, show A ^ 4 = A*A*A*A by simp [pow_succ]] using h

private lemma pure_bound {A B C D : Op}
    (hA : A.IsPositive) (hB : B.IsPositive) (hC : C.IsPositive) (hD : D.IsPositive) :
    ‖A‖^4 + ‖B‖^4 + ‖C‖^4 + ‖D‖^4 ≤ F A B C D := by
  unfold F
  rw [pure_word hA, pure_word hB, pure_word hC, pure_word hD]
  iterate 11 apply le_add_of_le_of_nonneg _ (by positivity)
  exact le_of_eq (by ring)

private lemma singular {T : Op} (ht : ‖T‖ = 1) :
    ∃ x y, T y = x ∧ star T x = y ∧ ⟪x, x⟫ = 1 ∧ ⟪y, y⟫ = 1 := by
  have : Nontrivial E := by
    by_contra! hs
    have hz : T = 0 := by ext; exact Subsingleton.elim _ _
    simp [hz] at ht
  obtain ⟨y, hy, hm⟩ := (isCompact_sphere (0 : E) 1).exists_isMaxOn
    (NormedSpace.sphere_nonempty.mpr zero_le_one) T.continuous.norm.continuousOn
  rw [Metric.mem_sphere, dist_zero_right] at hy
  have hx : ‖T y‖ = 1 := by
    rw [← ht]
    exact le_antisymm (by simpa [hy] using T.le_opNorm y)
      (opNorm_le_of_unit_norm (norm_nonneg _) fun z hz => hm (by simpa using hz))
  refine ⟨T y, y, rfl, ?_, by rw [real_inner_self_eq_norm_sq, hx, one_pow],
    by rw [real_inner_self_eq_norm_sq, hy, one_pow]⟩
  have hn := (star T).le_opNorm (T y)
  rw [norm_star T, ht, hx, one_mul] at hn
  have hi : ⟪star T (T y), y⟫ = 1 := by
    rw [star_eq_adjoint, adjoint_inner_left, real_inner_self_eq_norm_sq, hx, one_pow]
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  apply le_antisymm _ (sq_nonneg _)
  rw [norm_sub_sq_real, hi, hy]
  nlinarith only [hn, norm_nonneg (star T (T y))]

private lemma normalized (refute : Refute) {A B C D : Op}
    (hA : A.IsPositive) (hB : B.IsPositive) (hC : C.IsPositive) (hD : D.IsPositive)
    (ht : ‖A*B*C*D‖ = 1) :
    927 + (‖A‖^4 + ‖B‖^4 + ‖C‖^4 + ‖D‖^4) / 4 ≤ 4 * F A B C D := by
  by_contra! h
  have hp := pure_bound hA hB hC hD
  have hlim (T : Op) (ht' : ‖T‖^4 ≤ ‖A‖^4 + ‖B‖^4 + ‖C‖^4 + ‖D‖^4) : ‖T‖ ≤ 4 := by
    by_contra! hn
    linarith only [h, hp, ht', pow_lt_pow_left₀ hn (by norm_num) (show (4 : ℕ) ≠ 0 by decide)]
  obtain ⟨x, y, hxy, hyx, hx, hy⟩ := singular ht
  simp only [star_mul, hA.isSelfAdjoint.star_eq, hB.isSelfAdjoint.star_eq,
    hC.isSelfAdjoint.star_eq, hD.isSelfAdjoint.star_eq] at hyx
  change A (B (C (D y))) = x at hxy
  change D (C (B (A x))) = y at hyx
  have hur : ⟪A x, B (C (D y))⟫ = 1 := by rw [hA.inner_left_eq_inner_right, hxy, hx]
  have hpq : ⟪B (A x), C (D y)⟫ = 1 := by rw [hB.inner_left_eq_inner_right, hur]
  have hsv : ⟪C (B (A x)), D y⟫ = 1 := by rw [hC.inner_left_eq_inner_right, hpq]
  refine refute hA hB hC hD (hlim A ?_) (hlim B ?_) (hlim C ?_) (hlim D ?_) h
    (x := x) (y := y) rfl rfl rfl hyx rfl rfl rfl hxy hx hur hpq hsv hy
  all_goals linarith only [pow_nonneg (norm_nonneg A) 4, pow_nonneg (norm_nonneg B) 4,
    pow_nonneg (norm_nonneg C) 4, pow_nonneg (norm_nonneg D) 4]

private lemma local_bound (refute : Refute) {A B C D : Op}
    (hA : A.IsPositive) (hB : B.IsPositive) (hC : C.IsPositive) (hD : D.IsPositive) :
    927 * ‖A*B*C*D‖ + (‖A‖^4 + ‖B‖^4 + ‖C‖^4 + ‖D‖^4) / 4 ≤ 4 * F A B C D := by
  rcases (norm_nonneg (A*B*C*D)).eq_or_lt with hz | hz
  · have hp : 0 ≤ ‖A‖^4 + ‖B‖^4 + ‖C‖^4 + ‖D‖^4 := by positivity
    linarith only [pure_bound hA hB hC hD, hz, hp]
  let a := Real.sqrt (Real.sqrt ‖A*B*C*D‖⁻¹)
  have ha : 0 < a := by unfold a; positivity
  have he : a^4 * ‖A*B*C*D‖ = 1 := by
    unfold a
    rw [show 4 = (2 : ℕ) * 2 by decide, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt (by positivity), inv_mul_cancel₀ hz.ne']
  have ht := (scale_word ha.le A B C D).trans he
  have h := normalized refute (hA.smul_of_nonneg ha.le) (hB.smul_of_nonneg ha.le)
    (hC.smul_of_nonneg ha.le) (hD.smul_of_nonneg ha.le) ht
  rw [scale_F ha.le] at h
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos ha, mul_pow] at h
  apply le_of_mul_le_mul_left _ (pow_pos ha 4)
  linarith only [h, he]

private lemma gap_real (refute : Refute) (A : Label → Op) (h : ∀ i, (A i).IsPositive) :
    1024 * (W A - D A) ≥ H A - D A := by
  apply average_gap A h
  intro σ
  have he := Equiv.sum_comp σ (fun j => ‖A j‖ ^ 4)
  rw [Fin.sum_univ_four] at he
  rw [H, ← he]
  exact local_bound refute (h _) (h _) (h _) (h _)

end Real

/-- Restrict the scalars to ℝ. Every ordered product retains its operator norm. -/
theorem gap (refute : Refute) {𝕜 : Type} [RCLike 𝕜] {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    (A : Label → E →L[𝕜] E) (h : ∀ i, (A i).IsPositive) :
    1024 * (W A - D A) ≥ H A - D A := by
  let : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal 𝕜 E
  have : FiniteDimensional ℝ E := Module.Finite.trans 𝕜 E
  let B := fun i => (A i).restrictScalars ℝ
  have hb (i : Label) : (B i).IsPositive := by
    constructor
    · intro x y
      change ⟪A i x, y⟫ = ⟪x, A i y⟫
      rw [real_inner_eq_re_inner 𝕜, real_inner_eq_re_inner 𝕜,
        (h i).inner_left_eq_inner_right]
    · intro x
      change 0 ≤ ⟪A i x, x⟫
      rw [real_inner_eq_re_inner 𝕜]
      exact (h i).re_inner_nonneg_left x
  have hw (i j k l : Label) :
      ‖B i * B j * B k * B l‖ = ‖A i * A j * A k * A l‖ :=
    norm_restrictScalars (𝕜' := ℝ) (A i * A j * A k * A l)
  have hn (i : Label) : ‖B i‖ = ‖A i‖ := norm_restrictScalars (𝕜' := ℝ) (A i)
  simpa only [W, D, H, hw, hn] using gap_real refute B hb

end Four
