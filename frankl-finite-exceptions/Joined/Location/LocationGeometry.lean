module

public import Joined.Window.LocationRates
public import Joined.Window.LocationWidth
public import Joined.Window.NearWidth
public import Joined.Window.Parameters

@[expose] public section

open Filter
open scoped Topology

namespace Window

namespace Location

theorem location_rank_tendsto {s : Sequence} {K : ℕ → ℕ}
    (hs : s.Base) (hCase : LocationCase s) (hLoc : LocationWidths s K) :
    Tendsto K atTop atTop := by
  obtain ⟨c, _, hc, _, hComp⟩ := location_rank_comparison hs hCase hLoc
  have hW := (Sequence.width_tendsto hs).const_mul_atTop hc
  have hCmp : ∀ᶠ i in atTop, c * (s.params i).W ≤ (K i : ℝ) :=
    hComp.mono fun i hi => hi.1
  have hRes := tendsto_atTop_mono' _ hCmp hW
  refine tendsto_atTop.mpr fun n => ?_
  exact (hRes.eventually_ge_atTop (n : ℝ)).mono fun _ hn => by exact_mod_cast hn

theorem location_lambda_sq_div_rank {s : Sequence} {K : ℕ → ℕ}
    (hs : s.Base) (hCase : LocationCase s) (hLoc : LocationWidths s K) :
    Tendsto (fun i => (s.params i).lam^2 / (K i : ℝ)) atTop (𝓝 0) := by
  have hLamθ : Tendsto (fun i => (s.params i).lam * (s.params i).θ) atTop (𝓝 0) := by
    rcases hCase with ⟨L, hL, _⟩ | hΔ
    · simpa only [mul_zero] using hL.2.mul hs.2.2
    · have hz := hΔ.2.1.pow 2
      simp only [zero_pow (by decide : 2 ≠ 0)] at hz
      have hSmall := hs.2.2.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/4))
      refine squeeze_zero' (Eventually.of_forall fun i =>
        mul_nonneg ((by norm_num : (0 : ℝ) ≤ 1/100).trans (Sequence.lambda_lower hs i))
          (Sequence.theta_pos hs i).le) ?_ hz
      filter_upwards [hSmall] with i hi
      rw [Parameters.Z, Real.sq_sqrt (Sequence.Zsq_nonneg hs i)]
      exact (rough_zsq_bounds (hs.1 i).1 (hs.1 i).2.2.1 hi.le).1
  obtain ⟨c, _, hc, _, hComp⟩ := location_rank_comparison hs hCase hLoc
  have hUpper := hLamθ.const_mul (2 / c)
  rw [mul_zero] at hUpper
  refine squeeze_zero' (Eventually.of_forall fun _ =>
    div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) ?_ hUpper
  filter_upwards [hComp] with i hi
  let a := s.params i
  have hθ := Sequence.theta_pos hs i
  have hwP := width_parameters (hs.1 i).1 (hs.1 i).2.2.1
  have hLam : 0 < a.lam := (by norm_num : (0 : ℝ) < 1/100).trans_le (Sequence.lambda_lower hs i)
  have hϑ := hwP.2.1
  have hW : 0 < a.W := div_pos hLam hϑ
  calc
    _ ≤ a.lam^2 / (c * a.W) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos hc hW) hi.1
    _ = (1 / c) * (a.lam * a.ϑ) := by unfold Parameters.W; field_simp
    _ ≤ (2 / c) * (a.lam * a.θ) := by
      calc
        _ ≤ (1 / c) * (a.lam * (a.θ + a.θ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hwP.2.2.2.1 hLam.le) (by positivity)
        _ = _ := by ring

theorem location_lambda_div_root_rank {s : Sequence} {K : ℕ → ℕ}
    (hs : s.Base) (hCase : LocationCase s) (hLoc : LocationWidths s K) :
    Tendsto (fun i => (s.params i).lam / (Split.pure (s.params i) (K i)).P) atTop (𝓝 0) := by
  have h := (location_lambda_sq_div_rank hs hCase hLoc).sqrt
  rw [Real.sqrt_zero] at h
  apply h.congr
  intro i
  rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq
    ((by norm_num : (0 : ℝ) ≤ 1/100).trans (Sequence.lambda_lower hs i))]
  rfl

/-- Location widths keep the prefix away from the right endpoint and place
its expected rank within a bounded multiple of λ of the block cutoff. -/
theorem location_prefix_mean {s : Sequence} {K : ℕ → ℕ}
    (hs : s.Base) (hCase : LocationCase s) (hLoc : LocationWidths s K) :
    ∀ᶠ i in atTop, let a := s.params i; let b := Split.pure a (K i)
      ((b.m : ℝ) ≤ 3 * a.n / 4) ∧
      (K i : ℝ) ≤ a.p * b.m ∧ a.p * b.m - K i ≤ (a.lam + a.lam + a.lam) := by
  obtain ⟨κ, hκ, hComp⟩ := location_width_comparable hs hCase
  have hNear := hLoc.2.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 3/2))
  filter_upwards [hComp, hNear] with i hi hni
  let a := s.params i
  let b := Split.pure a (K i)
  have hV := (hs.1 i).1
  have hu := (hs.1 i).2.2.1
  have htN : a.t + a.d ≤ a.n := hV.2.2
  have ht : 0 < a.t := hV.2.1
  have hn : 0 < (a.n : ℝ) := by exact_mod_cast (show 0 < a.n by omega)
  have hr : 0 < (a.r : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 3) hV.1)
  have hu' : 0 ≤ (a.u : ℝ) := by exact_mod_cast hu
  have hT : 0 < (a.t : ℝ) := by exact_mod_cast ht
  have hDen : 0 < (a.t : ℝ) + a.t + a.u := by positivity
  have hwEq := (width_parameters hV hu).2.2.2.2.1
  have hwPos : 0 < a.w := by rw [hwEq]; positivity
  have hLocPos : 0 < a.locationWidth := (mul_pos hκ hwPos).trans_le hi.1
  have hM : (b.m : ℝ) ≤ (3/2 : ℝ) * a.w :=
    ((div_lt_iff₀ hLocPos).1 hni).le.trans (mul_le_mul_of_nonneg_left hi.2 (by norm_num))
  have hwHalf := (width_parameters hV hu).2.2.2.2.2.1
  have hId : a.p * b.m - (K i : ℝ) = a.lam + a.U * (b.m / (a.n : ℝ)) := by
    have huEq : (a.u : ℝ) = (a.r : ℝ) * a.d - a.n := by simp [Parameters.u]
    unfold Parameters.lam Parameters.U Parameters.p
    rw [huEq]
    simp only [b, Split.pure, width, Nat.cast_add, Nat.cast_mul]
    field_simp
    ring
  have hU : 0 ≤ a.U := div_nonneg hu' hr.le
  have hL : 0 ≤ a.lam := div_nonneg hT.le hr.le
  refine ⟨by linarith [mul_le_mul_of_nonneg_left hwHalf (by norm_num : (0 : ℝ) ≤ 3/2)], ?_, ?_⟩
  · have hMu : 0 ≤ a.lam + a.U * (b.m / (a.n : ℝ)) := by positivity
    linarith only [hId, hMu]
  · have hScale : a.U * (a.w / (a.n : ℝ)) ≤ a.lam := by
      rw [hwEq,
        show (a.n : ℝ) * a.t / ((a.t : ℝ) + a.t + a.u) / a.n =
          a.t / ((a.t : ℝ) + a.t + a.u) by field_simp]
      unfold Parameters.U Parameters.lam
      calc
        _ = (((a.u : ℝ) * a.t) / ((a.t : ℝ) + a.t + a.u)) / a.r := by ring
        _ ≤ _ := by
          apply div_le_div_of_nonneg_right _ hr.le
          apply (div_le_iff₀ hDen).2
          nlinarith only [sq_nonneg (a.t : ℝ)]
    have hScale' : a.U * (b.m / (a.n : ℝ)) ≤ (3/2 : ℝ) * (a.U * (a.w / (a.n : ℝ))) := by
      calc
        _ ≤ a.U * (((3/2 : ℝ) * a.w) / (a.n : ℝ)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hM hn.le) hU
        _ = _ := by ring
    linarith only [hId, hScale', mul_le_mul_of_nonneg_left hScale (by norm_num : (0 : ℝ) ≤ 3/2), hL]

end Location
end Window
