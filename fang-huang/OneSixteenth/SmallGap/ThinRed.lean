module
public import OneSixteenth.SmallGap.CosProd
public import OneSixteenth.SmallGap.Proj
public import OneSixteenth.SmallGap.Cert
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.MeanInequalities

@[expose] public section


/-! Reduction of the thinned-sum bound (5) to two one-dimensional
analytic facts, `AbsIntegral` and `ThinIntegral`. Proved here: the product formula for
`𝔼 cos(tD)`, Fubini over the finite probability space, weighted AM–GM, and the substitution
`t ↦ aᵢ t`. -/
namespace FangHuang
namespace SG
open Finset MeasureTheory Set
variable {n : ℕ}

/-- **Fact (A)**, proved by `absIntegral_of` and `sinSqIntegral`. `|z| = (2/π) ∫₀^∞ (1 - cos tz)/t² dt`, with integrability. -/
def AbsIntegral : Prop := ∀ z : ℝ,
  IntegrableOn (fun t => (1 - Real.cos (t * z)) / t ^ 2) (Ioi 0) ∧
  ∫ t in Ioi (0:ℝ), (1 - Real.cos (t * z)) / t ^ 2 = Real.pi / 2 * |z|

/-- **Fact (B)**, proved by `thinIntegral_of'` and `thinIntegral'`. For real `r ≥ m ≥ 1`, `m` an integer, `p = 3/25`:
`H(r) = (2/π) ∫₀^∞ (1 - (1 - p sin² t)^r)/t² dt ≥ √(r/m) · amp(m)`. This combines
`B(r) ≥ B(m)` (monotonicity in `r`) with `B(m) = amp(m)/√m` (binomial expansion). -/
def ThinIntegral : Prop := ∀ (r : ℝ) (m : ℕ), 1 ≤ m → (m:ℝ) ≤ r →
  IntegrableOn (fun t => (1 - (1 - 3/25 * Real.sin t ^ 2) ^ r) / t ^ 2) (Ioi 0) ∧
  Real.sqrt (r / m) * (ampQ m : ℝ) ≤
    2 / Real.pi * ∫ t in Ioi (0:ℝ), (1 - (1 - 3/25 * Real.sin t ^ 2) ^ r) / t ^ 2

local notation "μ0" => (volume.restrict (Ioi (0:ℝ)))

theorem int_ex (G : Vertex n → ℝ → ℝ) (h : ∀ x, Integrable (G x) μ0) :
    Integrable (fun t => ex (fun x => G x t)) μ0 ∧
      ∫ t, ex (fun x => G x t) ∂μ0 = ex (fun x => ∫ t, G x t ∂μ0) := by
  unfold ex
  refine ⟨(integrable_finsetSum _ fun x _ => h x).div_const _, ?_⟩
  rw [integral_div, integral_finsetSum _ fun x _ => h x]

theorem int_wt (G : Finset (Fin n) → ℝ → ℝ) (h : ∀ J, Integrable (G J) μ0) :
    Integrable (fun t => ∑ J, wtJ (3/25) J * G J t) μ0 ∧
      ∫ t, ∑ J, wtJ (3/25) J * G J t ∂μ0 = ∑ J, wtJ (3/25) J * ∫ t, G J t ∂μ0 := by
  refine ⟨integrable_finsetSum _ fun J _ => (h J).const_mul _, ?_⟩
  rw [integral_finsetSum _ fun J _ => (h J).const_mul _]
  exact sum_congr rfl fun J _ => integral_const_mul _ _

/-- Substitution `s = a t`. -/
theorem scale (r a : ℝ) (ha : 0 < a)
    (hi : IntegrableOn (fun t => (1 - (1 - 3/25 * Real.sin t ^ 2) ^ r) / t ^ 2) (Ioi 0)) :
    IntegrableOn (fun t => (1 - (1 - 3/25 * Real.sin (a * t) ^ 2) ^ r) / t ^ 2) (Ioi 0) ∧
    ∫ t in Ioi (0:ℝ), (1 - (1 - 3/25 * Real.sin (a * t) ^ 2) ^ r) / t ^ 2 =
      a * ∫ t in Ioi (0:ℝ), (1 - (1 - 3/25 * Real.sin t ^ 2) ^ r) / t ^ 2 := by
  set g : ℝ → ℝ := fun t => (1 - (1 - 3/25 * Real.sin t ^ 2) ^ r) / t ^ 2
  have e : (fun t => (1 - (1 - 3/25 * Real.sin (a * t) ^ 2) ^ r) / t ^ 2) = fun t => a^2 * g (a * t) := by
    funext t; simp only [g]
    rcases eq_or_ne t 0 with h | h
    · subst h; simp
    · field_simp
  rw [e]
  have hi' : IntegrableOn (fun t => g (a * t)) (Ioi 0) :=
    (integrableOn_Ioi_comp_mul_left_iff g 0 ha).mpr (by rw [mul_zero]; exact hi)
  refine ⟨hi'.const_mul _, ?_⟩
  rw [integral_const_mul, integral_comp_mul_left_Ioi g 0 ha, mul_zero, smul_eq_mul]
  field_simp

/-- The thinned-sum bound for arbitrary nonnegative coefficients, from (A) and (B). -/
theorem thin_generic (hA : AbsIntegral) (hB : ThinIntegral) (a : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i)
    (M : ℕ) (hM : 1 ≤ M) (hMr : ∀ i, (M:ℝ) * a i ^ 2 ≤ ∑ j, a j ^ 2) :
    Real.sqrt ((∑ j, a j ^ 2) / M) * (ampQ M : ℝ) ≤
      ∑ J, wtJ (3/25) J * ex (fun x => ex (fun x' => |Dj a J x x'|)) := by
  set w := ∑ j, a j ^ 2 with hw
  have hpi : 0 < Real.pi := Real.pi_pos
  rcases (show 0 ≤ w from sum_nonneg fun j _ => sq_nonneg _).lt_or_eq with hw0 | hw0
  swap
  · rw [← hw0, zero_div, Real.sqrt_zero, zero_mul]
    exact sum_nonneg fun J _ => mul_nonneg (wt0 J)
      (ex_nonneg fun x => ex_nonneg fun x' => abs_nonneg _)
  -- kernels
  set k : ℝ → ℝ → ℝ := fun z t => (1 - Real.cos (t * z)) / t ^ 2
  have hk (z : ℝ) : |z| = 2 / Real.pi * ∫ t, k z t ∂μ0 := by
    rw [(hA z).2]; field_simp
  have hki (z : ℝ) : Integrable (k z) μ0 := (hA z).1
  -- Fubini over the finite space
  have I1 (J : Finset (Fin n)) (x : Vertex n) :=
    int_ex (fun x' t => k (Dj a J x x') t) (fun x' => hki _)
  have I2 (J : Finset (Fin n)) := int_ex (fun x t => ex (fun x' => k (Dj a J x x') t)) (fun x => (I1 J x).1)
  have I3 := int_wt (fun J t => ex (fun x => ex (fun x' => k (Dj a J x x') t))) (fun J => (I2 J).1)
  set Φ : ℝ → ℝ := fun t => ∏ i, (1 - 3/25 * Real.sin (a i * t) ^ 2)
  have hΦ (t : ℝ) : ∑ J, wtJ (3/25) J * ex (fun x => ex (fun x' => k (Dj a J x x') t)) = (1 - Φ t) / t ^ 2 := by
    have e (J : Finset (Fin n)) : ex (fun x => ex (fun x' => k (Dj a J x x') t)) =
        1 / t^2 * 1 + (-1 / t^2) * ex (fun x => ex (fun x' => Real.cos (t * Dj a J x x'))) := by
      rw [← ex_const (n := n) 1, ← ex_lin]
      refine ex_congr fun x => ?_
      rw [← ex_const (n := n) 1, ← ex_lin]
      refine ex_congr fun x' => ?_
      simp only [k, ex_const]; ring
    simp_rw [e, mul_add, sum_add_distrib, ← sum_mul, wt_sum, mul_left_comm _ (-1 / t^2), ← mul_sum,
      cos_prod]
    simp only [Φ]; ring
  have LHSeq : ∑ J, wtJ (3/25) J * ex (fun x => ex (fun x' => |Dj a J x x'|)) =
      2 / Real.pi * ∫ t, (1 - Φ t) / t ^ 2 ∂μ0 := by
    rw [← funext hΦ, I3.2, mul_sum]
    refine sum_congr rfl fun J _ => ?_
    rw [(I2 J).2]
    have : ex (fun x => ex (fun x' => |Dj a J x x'|)) =
        2 / Real.pi * ex (fun x => ∫ t, ex (fun x' => k (Dj a J x x') t) ∂μ0) := by
      rw [← ex_mul]
      refine ex_congr fun x => ?_
      rw [(I1 J x).2, ← ex_mul]
      exact ex_congr fun x' => hk _
    rw [this]; ring
  have Φint : Integrable (fun t => (1 - Φ t) / t ^ 2) μ0 := by rw [← funext hΦ]; exact I3.1
  -- weighted AM–GM
  set P := univ.filter fun i => 0 < a i
  set ω : Fin n → ℝ := fun i => a i ^ 2 / w
  set rr : Fin n → ℝ := fun i => w / a i ^ 2
  have hy (i : Fin n) (t : ℝ) : 0 ≤ 1 - 3/25 * Real.sin (a i * t) ^ 2 := by
    have := Real.sin_sq_le_one (a i * t); nlinarith
  have hP (i : Fin n) : i ∉ P → a i = 0 := fun h => by
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at h; exact le_antisymm h (ha i)
  have hωs : ∑ i ∈ P, ω i = 1 := by
    simp only [ω]; rw [← sum_div, div_eq_one_iff_eq hw0.ne', hw]
    rw [← sum_filter_add_sum_filter_not univ (fun i => 0 < a i)]
    have : ∑ i ∈ univ.filter (fun i => ¬ 0 < a i), a i ^ 2 = 0 :=
      sum_eq_zero fun i hi => by rw [hP i (by simpa [P] using (mem_filter.mp hi).2)]; ring
    rw [this, add_zero]
  have amgm (t : ℝ) : Φ t ≤ ∑ i ∈ P, ω i * (1 - 3/25 * Real.sin (a i * t) ^ 2) ^ rr i := by
    have e1 : Φ t = ∏ i ∈ P, (1 - 3/25 * Real.sin (a i * t) ^ 2) := by
      simp only [Φ]
      rw [← prod_filter_mul_prod_filter_not univ (fun i => 0 < a i)]
      have : ∏ i ∈ univ.filter (fun i => ¬ 0 < a i), (1 - 3/25 * Real.sin (a i * t) ^ 2) = 1 :=
        prod_eq_one fun i hi => by rw [hP i (by simpa [P] using (mem_filter.mp hi).2)]; simp
      rw [this, mul_one]
    have e2 : ∏ i ∈ P, (1 - 3/25 * Real.sin (a i * t) ^ 2) =
        ∏ i ∈ P, ((1 - 3/25 * Real.sin (a i * t) ^ 2) ^ rr i) ^ ω i := by
      refine prod_congr rfl fun i hi => ?_
      have hai : 0 < a i := (mem_filter.mp hi).2
      have : ω i = (rr i)⁻¹ := by simp only [ω, rr]; rw [inv_div]
      rw [this, Real.rpow_rpow_inv (hy i t) (by simp only [rr]; positivity)]
    rw [e1, e2]
    exact Real.geom_mean_le_arith_mean_weighted P ω _ (fun i _ => by positivity) hωs
      (fun i _ => Real.rpow_nonneg (hy i t) _)
  -- the one-dimensional integrals
  have hrM (i : Fin n) (hi : i ∈ P) : (M:ℝ) ≤ rr i := by
    have hai : 0 < a i := (mem_filter.mp hi).2
    simp only [rr]; rw [le_div_iff₀ (by positivity)]; exact hMr i
  have hS (i : Fin n) (hi : i ∈ P) := scale (rr i) (a i) (mem_filter.mp hi).2 (hB (rr i) M hM (hrM i hi)).1
  have rhs_int : Integrable (fun t => ∑ i ∈ P, ω i * ((1 - (1 - 3/25 * Real.sin (a i * t) ^ 2) ^ rr i) / t ^ 2)) μ0 :=
    integrable_finsetSum _ fun i hi => (hS i hi).1.const_mul _
  have mono : ∫ t, ∑ i ∈ P, ω i * ((1 - (1 - 3/25 * Real.sin (a i * t) ^ 2) ^ rr i) / t ^ 2) ∂μ0 ≤
      ∫ t, (1 - Φ t) / t ^ 2 ∂μ0 := by
    refine integral_mono rhs_int Φint fun t => ?_
    have e : ∑ i ∈ P, ω i * ((1 - (1 - 3/25 * Real.sin (a i * t) ^ 2) ^ rr i) / t ^ 2) =
        (1 - ∑ i ∈ P, ω i * (1 - 3/25 * Real.sin (a i * t) ^ 2) ^ rr i) / t ^ 2 := by
      have h1 : ∑ i ∈ P, ω i * (1 - (1 - 3/25 * Real.sin (a i * t) ^ 2) ^ rr i) =
          1 - ∑ i ∈ P, ω i * (1 - 3/25 * Real.sin (a i * t) ^ 2) ^ rr i := by
        simp only [mul_sub, mul_one, sum_sub_distrib, hωs]
      rw [← h1, sum_div]; exact sum_congr rfl fun i _ => by ring
    show _ ≤ (1 - Φ t) / t ^ 2
    rw [e]
    exact div_le_div_of_nonneg_right (by linarith [amgm t]) (sq_nonneg t)
  rw [integral_finsetSum _ fun i hi => (hS i hi).1.const_mul _] at mono
  rw [LHSeq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left mono (by positivity))
  rw [mul_sum]
  have key (i : Fin n) (hi : i ∈ P) : ω i * (Real.sqrt (w / M) * (ampQ M : ℝ)) ≤
      2 / Real.pi * ∫ t, ω i * ((1 - (1 - 3/25 * Real.sin (a i * t) ^ 2) ^ rr i) / t ^ 2) ∂μ0 := by
    have hai : 0 < a i := (mem_filter.mp hi).2
    rw [integral_const_mul, (hS i hi).2]
    have hb := (hB (rr i) M hM (hrM i hi)).2
    have hsq : a i * Real.sqrt (rr i / M) = Real.sqrt (w / M) := by
      rw [← Real.sqrt_sq hai.le, ← Real.sqrt_mul (sq_nonneg _)]
      congr 1; simp only [rr]; field_simp
    have := mul_le_mul_of_nonneg_left hb (show 0 ≤ ω i * a i by positivity)
    calc ω i * (Real.sqrt (w / M) * (ampQ M : ℝ)) = ω i * a i * (Real.sqrt (rr i / M) * ampQ M) := by
          rw [← hsq]; ring
      _ ≤ _ := this
      _ = _ := by ring
  calc Real.sqrt (w / M) * (ampQ M : ℝ) = ∑ i ∈ P, ω i * (Real.sqrt (w / M) * (ampQ M : ℝ)) := by
        rw [← sum_mul, hωs, one_mul]
    _ ≤ _ := sum_le_sum key

end SG
end FangHuang
