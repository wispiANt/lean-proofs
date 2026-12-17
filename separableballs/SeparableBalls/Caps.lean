module
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
public import Mathlib.Analysis.Normed.Module.Ball.Pointwise
public import Mathlib.Tactic.Module
@[expose] public section
noncomputable section
open Metric Set
open scoped RealInnerProductSpace Pointwise
namespace SeparableBalls
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
theorem closest : ∀ {P Q : Set E}, IsCompact P → IsCompact Q → Convex ℝ P → Convex ℝ Q →
  P.Nonempty → Q.Nonempty → (∀ p ∈ P, ∀ q ∈ Q, 2 ≤ ‖q - p‖) →
  ∃ p ∈ P, ∃ q ∈ Q, ∃ (e : E) (D : ℝ), ‖e‖ = 1 ∧ 2 ≤ D ∧ q = p + D • e ∧
    (∀ x ∈ P, ⟪x - p, e⟫ ≤ 0) ∧ (∀ x ∈ Q, 0 ≤ ⟪x - q, e⟫)
    := by
  intro P Q hP hQ cP cQ nP nQ gap
  obtain ⟨⟨p,q⟩, ⟨hp,hq⟩, hm⟩ := (hP.prod hQ).exists_isMinOn (nP.prod nQ)
    (f := fun z : E × E => ‖z.2 - z.1‖) (continuous_snd.sub continuous_fst).norm.continuousOn
  have hD := gap p hp q hq
  have hd : 0 < ‖q - p‖ := by linarith
  refine ⟨p, hp, q, hq, ‖q-p‖⁻¹ • (q-p), ‖q-p‖, ?_, hD, ?_, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd), inv_mul_cancel₀ hd.ne']
  · rw [smul_inv_smul₀ hd.ne', add_sub_cancel]
  · have hmin : ‖q-p‖ = ⨅ w : P, ‖q - w.val‖ := by
      let : Nonempty P := ⟨⟨p,hp⟩⟩
      symm
      refine ciInf_eq_of_forall_ge_of_forall_gt_exists_lt ?_ (fun _ h => ⟨⟨p,hp⟩,h⟩)
      intro w
      exact hm (show (w.val,q) ∈ P ×ˢ Q from ⟨w.property,hq⟩)
    intro x hx
    rw [real_inner_smul_right, real_inner_comm]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hd.le)
      ((norm_eq_iInf_iff_real_inner_le_zero cP hp).mp hmin x hx)
  · have hmin : ‖p-q‖ = ⨅ w : Q, ‖p - w.val‖ := by
      let : Nonempty Q := ⟨⟨q,hq⟩⟩
      symm
      refine ciInf_eq_of_forall_ge_of_forall_gt_exists_lt ?_ (fun _ h => ⟨⟨q,hq⟩,h⟩)
      intro w
      rw [norm_sub_rev p q, norm_sub_rev p]
      exact hm (show (p,w.val) ∈ P ×ˢ Q from ⟨hp,w.property⟩)
    intro x hx
    have h := (norm_eq_iInf_iff_real_inner_le_zero cQ hq).mp hmin x hx
    rw [← neg_sub q p, inner_neg_left, neg_nonpos] at h
    rw [real_inner_smul_right, real_inner_comm]
    exact mul_nonneg (inv_nonneg.mpr hd.le) h

theorem extent {P : Set E} {p e : E} (he : ‖e‖ = 1) (hs : ∀ x ∈ P, ⟪x-p,e⟫ ≤ 0)
    {x : E} (hx : x ∈ P + closedBall (0:E) 1) : ⟪x-p,e⟫ ≤ 1 := by
  obtain ⟨a, ha, y, hy, rfl⟩ := Set.mem_add.mp hx
  rw [mem_closedBall, dist_zero_right] at hy
  rw [add_sub_right_comm, inner_add_left]
  have h := real_inner_le_norm y e
  rw [he, mul_one] at h
  exact (add_le_add (hs a ha) (h.trans hy)).trans_eq (zero_add _)

theorem cap : ∀ {P : Set E} {p e v : E} {r t : ℝ}, ‖e‖ = 1 → ‖v‖ = 1 →
    ⟪v,e⟫ = 0 → (∀ x ∈ P, ⟪x - p, e⟫ ≤ 0) → 0 < t → t < 1 →
    p + t • e + r • v ∈ P + closedBall (0 : E) 1 →
    p + (r + (1 - Real.sqrt (1-t^2))) • v ∈ P + closedBall (0 : E) 1
    := by
  intro P p e v r t he hv hve hs ht ht' hx
  obtain ⟨a, ha, y, hy, hxy⟩ := Set.mem_add.mp hx
  rw [mem_closedBall, dist_zero_right] at hy
  have hty : t ≤ ⟪y,e⟫ := by
    have h := congrArg (fun z => ⟪z-p,e⟫) hxy
    simp only [inner_sub_left, inner_add_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, he, hve] at h
    have h' := hs a ha
    rw [inner_sub_left] at h'
    linarith
  have hsqrt : Real.sqrt (1-t^2) ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith)
  have hz : ‖y - t • e‖ ≤ Real.sqrt (1-t^2) := by
    apply Real.le_sqrt_of_sq_le
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, he,
      Real.norm_eq_abs, abs_of_pos ht, mul_one]
    nlinarith [norm_nonneg y]
  refine Set.mem_add.mpr ⟨a, ha, (y - t • e) + (1 - Real.sqrt (1-t^2)) • v, ?_, ?_⟩
  · rw [mem_closedBall, dist_zero_right]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, hv, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hsqrt)]
    linarith
  · rw [← add_assoc, ← add_sub_assoc, hxy]
    module

end SeparableBalls
