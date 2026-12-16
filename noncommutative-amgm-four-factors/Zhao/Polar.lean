module

public import Zhao.Dimension

@[expose] public section

/-! Polar correction with an exact prescribed column, and residual control. -/

noncomputable section
namespace Zhao
open Finset InnerProductSpace ContinuousLinearMap RCLike
open scoped MatrixOrder InnerProductSpace
set_option maxHeartbeats 1200000
variable {K : Type} [RCLike K] {n d m : ℕ}

/-- Polar correction of an injective contraction. It fixes all directions
on which the original map preserves norm. -/
lemma polar (X : V K n →L[K] V K d) (hc : ∀ x, ‖X x‖ ≤ ‖x‖)
    (hi : ∀ x, X x = 0 → x = 0) :
    ∃ T : V K n →ₗᵢ[K] V K d, ∀ x, ‖X x - T x‖^2 ≤ ‖x‖^2 - ‖X x‖^2 := by
  obtain ⟨G, hg, he⟩ := root (isPositive_adjoint_comp_self X)
  have h (x) : ‖G x‖ = ‖X x‖ := by
    have hh := congrArg re (he x x)
    simp only [inner_self_eq_norm_sq, comp_apply, adjoint_inner_right] at hh
    nlinarith [norm_nonneg (G x), norm_nonneg (X x)]
  have hin : Function.Injective G.toLinearMap := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    apply hi
    rw [← norm_eq_zero, ← h]
    exact norm_eq_zero.mpr hx
  let L := LinearEquiv.ofBijective G.toLinearMap ⟨hin, LinearMap.injective_iff_surjective.mp hin⟩
  have hgL (x) : G (L.symm x) = x := L.apply_symm_apply x
  let T : V K n →ₗᵢ[K] V K d :=
    { X.toLinearMap.comp L.symm.toLinearMap with
      norm_map' := fun x => by
        change ‖X (L.symm x)‖ = _
        rw [← h, hgL] }
  have ht (x) : T (G x) = X x := by
    change X (L.symm (L x)) = _
    rw [L.symm_apply_apply]
  have hb (x) : re ⟪x,G x⟫_K ≤ ‖x‖^2 := by
    apply le_trans (re_le_norm _)
    apply (norm_inner_le_norm _ _).trans
    rw [h, sq]
    exact mul_le_mul_of_nonneg_left (hc x) (norm_nonneg _)
  refine ⟨T, fun x => ?_⟩
  rw [← ht, ← map_sub, T.norm_map, T.norm_map, norm_sub_sq (𝕜 := K),
    hg.inner_left_eq_inner_right]
  linarith [psd_norm hg hb x]

variable {A : Fin n → Op K d} {v : V K d}
namespace Frame
variable (f : Frame A v) {e : V K n} {t : ℝ}

/-- Adjoin the exact prescribed column before correcting the polar factor. -/
lemma correct (he : ‖e‖ = 1) (ht : 0 ≤ t) (hs : t ≤ 1/8)
    (hw : ∀ x, ⟪e,x⟫_K = 0 → ‖x‖^2 - ‖f.W x‖^2 ≤ (5*t)^2 * ‖x‖^2) :
    ∃ T : V K n →ₗᵢ[K] V K d, T e = v ∧
      ∀ x, ⟪e,x⟫_K = 0 → ‖f.W x - T x‖ ≤ 5*t * ‖x‖ ∧
        ‖T x‖^2 - ‖adjoint f.F (T x)‖^2 ≤ (8*t)^2 * ‖x‖^2 := by
  let X := f.W.comp (perp e) + rankOne K v e
  have xe : X e = v := by
    simp only [X, add_apply, comp_apply, perp_apply, rankOne_apply, unit_ip he, one_smul,
      sub_self, map_zero, zero_add]
  have xx (x) : ‖x‖^2 - ‖X x‖^2 = ‖perp e x‖^2 - ‖f.W (perp e x)‖^2 := by
    have ho : ⟪f.W (perp e x),v⟫_K = 0 := by
      rw [← inner_conj_symm, W, comp_apply, perp_orth f.unit, map_zero]
    rw [show X x = f.W (perp e x) + ⟪e,x⟫_K • v by simp [X, rankOne_apply],
      norm_add_sq (𝕜 := K), inner_smul_right, ho, mul_zero, map_zero, norm_smul, f.unit,
      perp_sq he]
    ring
  have hc (x) : ‖X x‖ ≤ ‖x‖ := by
    apply norm_from_sq _ (norm_nonneg _)
    linarith [xx x, pow_le_pow_left₀ (norm_nonneg _) (f.wcon (perp e x)) 2]
  have hi (x) (hx : X x = 0) : x = 0 := by
    have h := (xx x).le.trans (hw _ (perp_orth he x))
    rw [hx, norm_zero] at h
    have hu := pow_le_pow_left₀ (norm_nonneg _) (perp_le he x) 2
    have hh : (5*t)^2 < 1 := by nlinarith
    by_contra hh'
    nlinarith only [h, mul_lt_mul_of_pos_right hh (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hh')),
      mul_le_mul_of_nonneg_left hu (sq_nonneg (5*t))]
  obtain ⟨T, hT⟩ := polar X hc hi
  have hte : T e = v := by
    have h := hT e
    rw [xe, he, f.unit] at h
    exact (sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith : ‖v - T e‖ = 0))).symm
  refine ⟨T, hte, fun x hx => ?_⟩
  have h := hT x
  have hxx : X x = f.W x := by
    simp only [X, add_apply, comp_apply, perp_apply, rankOne_apply, hx, zero_smul, sub_zero, add_zero]
  rw [hxx] at h
  refine ⟨norm_from_sq (by rw [mul_pow]; exact h.trans (hw x hx)) (by positivity), ?_⟩
  have hy : perp v (T x) = T x := by
    rw [perp_apply, ← hte, T.inner_map_map, hx, zero_smul, sub_zero]
  have hi' : ⟪f.W x,T x⟫_K = ⟪x,adjoint f.F (T x)⟫_K := by
    rw [W, comp_apply, perp_sym, hy, adjoint_inner_right]
  rw [norm_sub_sq (𝕜 := K), hi', T.norm_map] at h
  have hz := sq_nonneg ‖x - adjoint f.F (T x)‖
  rw [norm_sub_sq (𝕜 := K)] at hz
  rw [T.norm_map]
  nlinarith only [hz, h, hw x hx, sq_nonneg (t*‖x‖)]

lemma residual (i : Fin n) (x : V K d) :
    ‖A i x - proj (f.a i) x‖^2 ≤ ‖x‖^2 - ‖adjoint f.F x‖^2 := by
  let E := fun j => A j - proj (f.a j)
  have hpos (j) : (E j).IsPositive := by
    apply mkpos
    · intro y z
      simp only [E, sub_apply, inner_sub_left, inner_sub_right,
        (f.data.pos j).inner_left_eq_inner_right,
        (isPositive_rankOne_self (𝕜 := K) (f.a j)).inner_left_eq_inner_right, proj]
    · intro y
      rw [show E j y = _ from sub_apply _ _ _, inner_sub_right, map_sub, form]
      exact sub_nonneg.mpr (f.minor _ _)
  have hsum (y) : ∑ j, re ⟪y,E j y⟫_K ≤ ‖y‖^2 - ‖adjoint f.F y‖^2 := by
    rw [adj_sq]
    simp only [E, sub_apply, inner_sub_right, map_sub, form, sum_sub_distrib, F, synth_apply]
    gcongr; exact f.data.total y
  have hle (y) := (part (fun j => (hpos j).re_inner_nonneg_right y) i).trans (hsum y)
  exact (psd_norm (hpos i) (fun y => (hle y).trans (sub_le_self _ (sq_nonneg _))) x).trans (hle x)

end Frame

end Zhao
