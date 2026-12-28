module

public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Tactic
public import Joined.Location.Conclusion
public import Joined.Location.LocationGeometry
public import Joined.Location.PrefixNormal
public import Joined.Normal
public import Joined.Window.Basic
public import Joined.Window.ScoreMoment

@[expose] public section

namespace Window.Location

open Filter Finset
open scoped Topology

/-- The benchmark objective at a relative displacement from its minimizing
prefix. This form is stable even when the minimizing prefix fraction vanishes. -/
theorem benchmark_objective_ratio (A B d x : ℝ) (hA : 0 < A) (hB : 0 < B)
    (hd : 0 < d) (hx : x ∈ Set.Ioo 0 1) :
    let x₀ := A / (A + B)
    let q := x / x₀
    let s := (1 - x) / (1 - x₀)
    (A * (1 - x) + B * x) / Real.sqrt (d * x * (1 - x)) /
      (2 * Real.sqrt (A * B / d)) = (q + s) / (2 * Real.sqrt (q * s)) := by
  intro x₀ q s
  have hsAB : 0 < A + B := add_pos hA hB
  have hx₀ : 0 < x₀ := div_pos hA hsAB
  have hx₀' : 0 < 1 - x₀ := sub_pos.mpr ((div_lt_one hsAB).mpr (lt_add_of_pos_right A hB))
  have hx₀id : 1 - x₀ = B / (A + B) := by dsimp [x₀]; field_simp; ring
  have hq : 0 < q := div_pos hx.1 hx₀
  have hs : 0 < s := div_pos (sub_pos.mpr hx.2) hx₀'
  have hRoot :
      Real.sqrt (d * x * (1 - x)) * Real.sqrt (A * B / d) =
        (A * B / (A + B)) * Real.sqrt (q * s) := by
    rw [← Real.sqrt_mul (mul_nonneg (mul_nonneg hd.le hx.1.le) (sub_nonneg.mpr hx.2.le))]
    have hR : (d * x * (1 - x)) * (A * B / d) =
        (A * B / (A + B))^2 * (q * s) := by
      dsimp [q, s]
      rw [hx₀id]
      dsimp [x₀]
      field_simp
    rw [hR, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hnum : A * (1 - x) + B * x = (A * B / (A + B)) * (q + s) := by
    dsimp [q, s]
    rw [hx₀id]
    dsimp [x₀]
    field_simp
    ring
  rw [div_div, mul_left_comm, hRoot, hnum]
  have hAB : A * B / (A + B) ≠ 0 := by positivity
  calc
    (A * B / (A + B) * (q + s)) / (2 * (A * B / (A + B) * Real.sqrt (q * s))) =
        (A * B / (A + B) * (q + s)) /
          (A * B / (A + B) * (2 * Real.sqrt (q * s))) := by ring_nf
    _ = _ := mul_div_mul_left _ _ hAB

/-- For a prefix of size at most half the population, relative control of
the prefix also controls the complementary fraction. -/
theorem benchmark_complement_ratio {x y : ℝ} (hy : 0 < y) (hy₂ : y ≤ 1/2) :
    |(1 - x) / (1 - y) - 1| ≤ |x / y - 1| := by
  have hy' : 0 < 1 - y := by linarith
  have ha : (1 - x) / (1 - y) - 1 = (y - x) / (1 - y) := by field_simp; ring
  have hb : x / y - 1 = (x - y) / y := by field_simp
  rw [ha, hb, abs_div, abs_div, abs_sub_comm y x, abs_of_pos hy', abs_of_pos hy]
  exact div_le_div_of_nonneg_left (abs_nonneg _) hy (by linarith)

/-- On the lower half the normal CDF lies above its tangent at zero. -/
theorem normal_cdf_lower_tangent {x : ℝ} (hx : x ≤ 0) :
    x ≤ Real.sqrt (2 * Real.pi) * (normalCDF x - 1/2) := by
  let C := Real.sqrt (2 * Real.pi)
  have hC : 0 < C := by dsimp [C]; positivity
  have hcdf (y : ℝ) : normalCDF y = LastTools.Phi y := (LastTools.Phi_eq_gaussian y).symm
  have h0 : normalCDF 0 = 1/2 := by rw [hcdf, LastTools.Phi_zero]
  let f (y : ℝ) := C * normalCDF y - y
  have hDer (y : ℝ) : HasDerivAt f (C * LastTools.phi y - 1) y := by
    have h := ((LastTools.hasDerivAt_Phi y).const_mul C).sub (hasDerivAt_id y)
    convert h using 1
    funext z
    simp [f, hcdf]
  have hNeg (y : ℝ) : C * LastTools.phi y - 1 ≤ 0 := by
    have hE := Real.exp_le_one_iff.mpr
      (show -(y^2)/2 ≤ 0 by nlinarith only [sq_nonneg y])
    unfold LastTools.phi
    change C * (Real.exp (-(y^2)/2) / C) - 1 ≤ 0
    rw [mul_div_cancel₀ _ hC.ne']
    linarith
  have ha : Antitone f := antitone_of_deriv_nonpos (fun y => (hDer y).differentiableAt)
    (fun y => by rw [(hDer y).deriv]; exact hNeg y)
  have h := ha hx
  change C * normalCDF 0 - 0 ≤ C * normalCDF x - x at h
  rw [h0] at h
  change x ≤ C * (normalCDF x - 1/2)
  linarith only [h]

/-- The algebraic optimum makes sense eventually in both location regimes. -/
theorem location_parameters_positive {s : Sequence} (hs : s.Base)
    (hCase : LocationCase s) :
    ∀ᶠ i in atTop, 0 < (s.params i).locationA ∧
      (s.params i).locationA ≤ (s.params i).locationB := by
  have hlog : (2/3 : ℝ) < Real.log 2 := by
    simpa only [mul_one, show (1 : ℝ) + 1 = 2 by norm_num, show (1 : ℝ) + 2 = 3 by norm_num]
      using Real.lt_log_one_add_of_pos (x := (1 : ℝ)) (by norm_num)
  have hLam : ∀ᶠ i in atTop, (2/3 : ℝ) < (s.params i).lam := by
    rcases hCase with ⟨L, hS, hL⟩ | hΔ
    · exact hS.2.eventually (lt_mem_nhds (hlog.trans_le hL))
    · exact hΔ.1.eventually_gt_atTop _
  filter_upwards [hLam] with i hi
  have hu : 0 ≤ (s.params i).U := div_nonneg (by exact_mod_cast (hs.1 i).2.2.1)
    (Nat.cast_nonneg _)
  unfold Parameters.locationA Parameters.locationB
  constructor <;> linarith

/-- The dimensionless benchmark objective tends to its optimum at every
location width. It compares relative prefix widths all the way to x₀ = 0. -/
theorem location_benchmark_objective {s : Sequence} {K : ℕ → ℕ}
    (hs : s.Base) (hCase : LocationCase s) (hLoc : LocationWidths s K) :
    Tendsto (fun i =>
      let a := s.params i
      let x := (width a (K i) : ℝ) / a.n
      (a.locationA * (1 - x) + a.locationB * x) /
        Real.sqrt ((a.d : ℝ) * x * (1 - x)) / a.locationZ) atTop (𝓝 1) := by
  let a := s.params
  let x i := (width (a i) (K i) : ℝ) / (a i).n
  let x₀ i := (a i).locationX
  let u i := x i / x₀ i
  let v i := (1 - x i) / (1 - x₀ i)
  have hK := (location_rank_tendsto hs hCase hLoc).eventually_ge_atTop 1
  have hPos := location_parameters_positive hs hCase
  have hX₀ : ∀ᶠ i in atTop, 0 < x₀ i ∧ x₀ i ≤ 1/2 := by
    filter_upwards [hPos] with i hi
    have hden := add_pos hi.1 (hi.1.trans_le hi.2)
    refine ⟨div_pos hi.1 hden, (div_le_iff₀ hden).mpr ?_⟩
    linarith only [hi.2]
  have hu : Tendsto u atTop (𝓝 1) := by
    apply hLoc.2.congr'
    filter_upwards [hLoc.1, hX₀] with i hp hx
    have hn : (0 : ℝ) < (a i).n := by exact_mod_cast (show 0 < (a i).n from (Nat.zero_le _).trans_lt hp.2)
    change (width (a i) (K i) : ℝ) / (x₀ i * (a i).n) =
      ((width (a i) (K i) : ℝ) / (a i).n) / x₀ i
    field_simp
  have hv : Tendsto v atTop (𝓝 1) := by
    apply Metric.tendsto_nhds.2
    intro e he
    filter_upwards [Metric.tendsto_nhds.1 hu e he, hX₀] with i hi hx
    rw [Real.dist_eq] at hi ⊢
    exact (benchmark_complement_ratio hx.1 hx.2).trans_lt hi
  have hratio : Tendsto (fun i => (u i + v i) / (2 * Real.sqrt (u i * v i))) atTop (𝓝 1) := by
    have h := (hu.add hv).div (((hu.mul hv).sqrt).const_mul 2)
      (by norm_num : 2 * Real.sqrt (1 * 1) ≠ 0)
    simpa only [Pi.div_def, mul_one, Real.sqrt_one, div_self (by norm_num : (1 : ℝ) + 1 ≠ 0),
      show (2 : ℝ) = 1 + 1 by norm_num] using h
  apply hratio.congr'
  filter_upwards [hPos, hLoc.1, hK] with i hab hp hk
  have hvalid := (hs.1 i).1
  have ht := hvalid.2.1
  have hn' : 0 < (a i).n := (Nat.zero_le _).trans_lt hp.2
  have hn : (0 : ℝ) < (a i).n := by exact_mod_cast hn'
  have hd : (0 : ℝ) < (a i).d := by exact_mod_cast (show 0 < (a i).d from (show 0 < K i from hk).trans_le hp.1)
  have hpw : 0 < width (a i) (K i) := by unfold width; exact (show 0 < (a i).t from ht).trans_le (Nat.le_add_right ..)
  have hx : x i ∈ Set.Ioo 0 1 := ⟨div_pos (by exact_mod_cast hpw) hn,
    (div_lt_one hn).mpr (by exact_mod_cast hp.2)⟩
  exact (benchmark_objective_ratio _ _ _ _ hab.1 (hab.1.trans_le hab.2) hd hx).symm

end Window.Location
