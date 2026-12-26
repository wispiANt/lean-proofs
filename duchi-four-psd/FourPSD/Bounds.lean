module

public import FourPSD.Statement

@[expose] public section

namespace Four

open ContinuousLinearMap InnerProductSpace
open scoped RealInnerProductSpace NNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
local notation "Op" => E →L[ℝ] E

/-- Real finite-dimensional positive operators admit a Gram factorization. -/
theorem gramFactor {T : Op} (hT : T.IsPositive) : ∃ R : Op, star R * R = T := by
  let b := hT.isSymmetric.eigenvectorBasis rfl
  let d := hT.isSymmetric.eigenvalues rfl
  let R := (b.toBasis.constr ℝ (fun i => Real.sqrt (d i) • b i)).toContinuousLinearMap
  have hR (i) : R (b i) = Real.sqrt (d i) • b i :=
    b.toBasis.constr_basis ℝ (fun i => Real.sqrt (d i) • b i) i
  refine ⟨R, ContinuousLinearMap.coe_injective (b.toBasis.ext fun i =>
    ext_inner_right_basis b.toBasis fun j => ?_)⟩
  change ⟪star R (R (b i)), b j⟫ = ⟪T (b i), b j⟫
  have hd : T (b i) = d i • b i := hT.isSymmetric.apply_eigenvectorBasis rfl i
  rw [star_eq_adjoint, adjoint_inner_left, hR, hR, hd, real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_left, orthonormal_iff_ite.mp b.orthonormal]
  by_cases hij : i = j
  · subst j
    simp [Real.mul_self_sqrt (show 0 ≤ d i from hT.toLinearMap.nonneg_eigenvalues rfl i)]
  · simp [hij]

private theorem form_pos {T : Op} (hT : T.IsPositive) {x : E} (hx : T x ≠ 0) :
    0 < ⟪x, T x⟫ := by
  obtain ⟨R, rfl⟩ := gramFactor hT
  change 0 < ⟪x, star R (R x)⟫
  rw [star_eq_adjoint, adjoint_inner_right, real_inner_self_eq_norm_sq]
  have h : R x ≠ 0 := by
    intro he
    apply hx
    change star R (R x) = 0
    rw [he, map_zero]
  exact pow_pos (norm_pos_iff.mpr h) 2

omit [FiniteDimensional ℝ E] in
private theorem cyclicRad (X Y : Op) :
    spectralRadius ℝ (X * Y) = spectralRadius ℝ (Y * X) := by
  unfold spectralRadius
  rw [quasispectrum.mul_comm X Y]

/-- Test the self-adjoint conjugate of M against R x, then move factors cyclically. -/
private theorem sandwich {T M : Op} (hT : T.IsPositive) (hM : IsSelfAdjoint M)
    (x : E) (X Y : Op) (he : T * M = X * Y) :
    ⟪T x, M (T x)⟫ ≤ ‖Y * X‖ * ⟪x, T x⟫ := by
  obtain ⟨R, rfl⟩ := gramFactor hT
  let S := R * M * star R
  have hs : IsSelfAdjoint S := by
    unfold IsSelfAdjoint S
    rw [star_mul, star_mul, star_star, hM.star_eq, mul_assoc]
  have hn : ‖S‖ ≤ ‖Y * X‖ := by
    have hh : (↑‖S‖₊ : ENNReal) ≤ ↑‖Y * X‖₊ := calc
      _ = spectralRadius ℝ S := (S.spectralRadius_eq_nnnorm hs).symm
      _ = spectralRadius ℝ (star R * (R * M)) := cyclicRad _ _
      _ = spectralRadius ℝ (X * Y) := by rw [← mul_assoc, he]
      _ = spectralRadius ℝ (Y * X) := cyclicRad _ _
      _ ≤ _ := spectralRadius_le_nnnorm _
    exact ENNReal.coe_le_coe.mp hh
  have h : ⟪R x, S (R x)⟫ ≤ ‖Y * X‖ * ⟪R x, R x⟫ := by
    rw [real_inner_self_eq_norm_sq]
    calc
      _ ≤ ‖R x‖ * ‖S (R x)‖ := real_inner_le_norm _ _
      _ ≤ ‖R x‖ * (‖Y * X‖ * ‖R x‖) := by
        exact mul_le_mul_of_nonneg_left ((S.le_opNorm _).trans
          (mul_le_mul_of_nonneg_right hn (norm_nonneg _))) (norm_nonneg _)
      _ = _ := by ring
  change ⟪star R (R x), M (star R (R x))⟫ ≤ ‖Y * X‖ * ⟪x, star R (R x)⟫
  rw [star_eq_adjoint, adjoint_inner_left, adjoint_inner_right]
  exact h

theorem lemma3 {A B C D : Op}
    (hA : A.IsPositive) (hB : B.IsPositive) (hC : C.IsPositive) (_hD : D.IsPositive)
    {x u p s y v q r : E}
    (ax : A x = u) (bu : B u = p) (cp : C p = s) (ds : D s = y)
    (dy : D y = v) (cv : C v = q) (bq : B q = r) (ar : A r = x)
    (_xx : ⟪x, x⟫ = 1) (ur : ⟪u, r⟫ = 1) (pq : ⟪p, q⟫ = 1)
    (sv : ⟪s, v⟫ = 1) (_yy : ⟪y, y⟫ = 1) :
    0 < ⟪u, p⟫ ∧ 0 < ⟪v, q⟫ ∧
    ⟪u, p⟫ / ⟪v, q⟫ ≤ ‖A*A*A*B‖ * ‖B*A*B*C‖ ∧
    ⟪u, p⟫ / ⟪v, q⟫ ≤ ‖A*A*B*A‖ * ‖B*A*B*C‖ ∧
    1 ≤ ‖A*A*B*C‖ * ‖D*D*C*B‖ := by
  have hp : p ≠ 0 := by intro he; simp [he] at pq
  have hq : q ≠ 0 := by intro he; simp [he] at pq
  have hu : u ≠ 0 := by intro he; simp [he] at ur
  have hv : v ≠ 0 := by intro he; simp [he] at sv
  have he : 0 < ⟪u, p⟫ := by rw [← bu]; exact form_pos hB (by rw [bu]; exact hp)
  have hf : 0 < ⟪v, q⟫ := by rw [← cv]; exact form_pos hC (by rw [cv]; exact hq)
  have haba : IsSelfAdjoint (A * B * A) := by
    unfold IsSelfAdjoint
    rw [star_mul, star_mul, hA.isSelfAdjoint.star_eq, hB.isSelfAdjoint.star_eq, mul_assoc]
  have hbab : IsSelfAdjoint (B * A * B) := by
    unfold IsSelfAdjoint
    rw [star_mul, star_mul, hA.isSelfAdjoint.star_eq, hB.isSelfAdjoint.star_eq, mul_assoc]
  have hr := sandwich hC hbab v C (B*A*B) rfl
  change ⟪C v, B (A (B (C v)))⟫ ≤ _ at hr
  rw [cv, ← hB.inner_left_eq_inner_right, bq, ar] at hr
  have bound (X Y : Op) (hm : A * (A*B*A) = X*Y) :
      ⟪u, p⟫ / ⟪v, q⟫ ≤ ‖Y * X‖ * ‖B*A*B*C‖ := by
    have hl := sandwich hA haba r X Y hm
    change ⟪A r, A (B (A (A r)))⟫ ≤ _ at hl
    rw [ar, ← hA.inner_left_eq_inner_right, ax, bu] at hl
    rw [div_le_iff₀ hf, mul_assoc]
    exact hl.trans (mul_le_mul_of_nonneg_left hr (norm_nonneg _))
  refine ⟨he, hf, ?_, ?_, ?_⟩
  · simpa only [mul_assoc] using bound (A*A*B) A (by simp only [mul_assoc])
  · simpa only [one_mul, mul_one] using bound (A*A*B*A) 1 (by simp [mul_assoc])
  · have h₁ := (A*A*B*C).le_opNorm v
    have h₂ := (D*D*C*B).le_opNorm u
    change ‖A (A (B (C v)))‖ ≤ _ at h₁
    change ‖D (D (C (B u)))‖ ≤ _ at h₂
    rw [cv, bq, ar, ax] at h₁
    rw [bu, cp, ds, dy] at h₂
    apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hu)
    rw [one_mul, mul_assoc]
    exact h₁.trans (mul_le_mul_of_nonneg_left h₂ (norm_nonneg _))

end Four
