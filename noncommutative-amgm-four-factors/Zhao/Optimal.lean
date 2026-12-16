module

public import Zhao.Stability
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-! Sharpness of the square-root rate, even with unrestricted isometries. -/

noncomputable section
namespace Zhao
open Finset InnerProductSpace ContinuousLinearMap RCLike
open scoped MatrixOrder InnerProductSpace
set_option maxHeartbeats 1200000
variable {K : Type} [RCLike K] {n d m : ℕ}

lemma norm_right (A : Op K n) (T : V K n →ₗᵢ[K] V K n) :
    ‖A.comp T.toContinuousLinearMap‖ = ‖A‖ := by
  have hsur : Function.Surjective T := (LinearMap.injective_iff_surjective
    (f := T.toLinearMap)).mp T.injective
  apply le_antisymm
  · apply opNorm_le_bound _ (norm_nonneg _)
    intro x
    change ‖A (T x)‖ ≤ _
    simpa only [T.norm_map] using A.le_opNorm (T x)
  · apply opNorm_le_bound _ (norm_nonneg _)
    intro x
    obtain ⟨y,rfl⟩ := hsur x
    rw [T.norm_map]
    exact (A.comp T.toContinuousLinearMap).le_opNorm y

/-- The slope cannot be hidden by a change of basis, even one moving the witness. -/
theorem model_error (hn : 1 ≤ n) {z : ℝ} (hz : 0 ≤ z)
    (T : V K n →ₗᵢ[K] V K n) (i : Fin n) :
    |z-1/2| / n ≤ error (model K n z i) (model K n (1/2) i) T := by
  have h := abs_norm_sub_norm_le
    ((model K n z i).comp T.toContinuousLinearMap)
    (T.toContinuousLinearMap.comp (model K n (1/2) i))
  rw [norm_right, T.norm_toContinuousLinearMap_comp] at h
  have he (a : ℝ) (ha : 0 ≤ a) : ‖model K n a i‖ = 1 - (1-a)*(1/(n:ℝ)) := by
    rw [model, proj, norm_rankOne, ← sq, u_sq hn ha]
  rw [he z hz, he _ (by norm_num), show 1 - (1-z)*(1/(n:ℝ)) - (1 - (1-1/2)*(1/(n:ℝ))) =
    (z-1/2)/(n:ℝ) by ring, abs_div, Nat.abs_cast] at h
  exact h

theorem model_deficit (hn : 1 ≤ n) {z : ℝ} (hz : 0 ≤ z) :
    endpoint n - loss (model K n z) (flat K n) = (1 - 1/(n:ℝ)) * (z-1/2)^2 := by
  rw [model_loss hn hz, endpoint]
  have h : (0:ℝ) < n := by exact_mod_cast hn
  field_simp
  ring

/-- At every fixed n and over either field, every power above one half
fails at arbitrarily small positive deficits, for every finite constant. -/
theorem optimal_exponent (hn : 2 ≤ n) {α C ε : ℝ} (hα : 1/2 < α) (hC : 0 ≤ C)
    (hε : 0 < ε) :
    ∃ (A : Fin n → Op K n) (v : V K n) (δ : ℝ),
      Data A ∧ ‖v‖ = 1 ∧ 0 < δ ∧ δ ≤ 1/(8*(n:ℝ)) ∧
      0 < endpoint n - loss A v ∧ endpoint n - loss A v ≤ δ^2 ∧
      endpoint n - loss A v < ε ∧
      ∀ (T : V K n →ₗᵢ[K] V K n) (i : Fin n),
        C * (endpoint n - loss A v) ^ α < error (A i) (model K n (1/2) i) T := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hn1 : 1 ≤ n := by omega
  let β := 2*α - 1
  have hb : 0 < β := by unfold β; linarith
  let r := 1/((n:ℝ)*(C+1))
  have hr : 0 < r := by unfold r; positivity
  let δ := min (min (ε/2) (1/(8*(n:ℝ)))) (r ^ (β⁻¹))
  have hd : 0 < δ := by unfold δ; positivity
  have ds : δ ≤ 1/(8*(n:ℝ)) := (min_le_left _ _).trans (min_le_right _ _)
  have de : δ ≤ ε/2 := (min_le_left _ _).trans (min_le_left _ _)
  have du : δ ≤ 1/2 := ds.trans ((div_le_iff₀ (by positivity)).mpr (by linarith))
  have hpow : δ ^ β ≤ r := by
    have h := Real.rpow_le_rpow hd.le (show δ ≤ r ^ (β⁻¹) from min_le_right _ _) hb.le
    rwa [Real.rpow_inv_rpow hr.le hb.ne'] at h
  let z := 1/2 + δ
  have hz : 0 ≤ z := by unfold z; positivity
  have hz1 : z ≤ 1 := by unfold z; linarith
  have hzδ : z-1/2 = δ := by unfold z; ring
  let g := endpoint n - loss (model K n z) (flat K n)
  have he : g = (1-1/(n:ℝ))*δ^2 := by rw [show g = _ from model_deficit hn1 hz, hzδ]
  have hg : 0 < g := by
    rw [he]
    exact mul_pos (sub_pos.mpr ((div_lt_iff₀ hn0).mpr (by linarith))) (by positivity)
  have hg' : g ≤ δ^2 := by rw [he]; nlinarith [mul_nonneg (one_div_pos.mpr hn0).le (sq_nonneg δ)]
  refine ⟨model K n z, flat K n, δ, model_data hn1 hz hz1, flat_unit hn1, hd, ds,
    hg, hg', hg'.trans_lt (by nlinarith), fun T i => ?_⟩
  apply lt_of_lt_of_le _ (model_error hn1 hz T i)
  rw [hzδ, abs_of_pos hd]
  have h1 : C * r < 1/(n:ℝ) := by
    unfold r
    have hcp : 0 < C+1 := by linarith
    field_simp
    linarith
  calc
    C * g ^ α ≤ C * (δ^2) ^ α :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hg.le hg' (by linarith)) hC
    _ = C * δ ^ β * δ := by
      rw [show δ^2 = δ ^ (2:ℝ) by norm_cast, ← Real.rpow_mul hd.le,
        show 2*α = β+1 by unfold β; ring, Real.rpow_add hd, Real.rpow_one]
      ring
    _ < 1/(n:ℝ) * δ := mul_lt_mul_of_pos_right
      ((mul_le_mul_of_nonneg_left hpow hC).trans_lt h1) hd
    _ = _ := by ring

end Zhao
