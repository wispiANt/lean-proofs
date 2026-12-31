module

public import Row
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

@[expose] public section
noncomputable section
namespace Barvinok.Shape
open Real Finset Filter
open scoped Topology
variable (n : ℕ) {t : ℝ}

theorem upper₂ (ht : 0 < t) : F₂ n t ≤ 1/(t+1/2) := by
  let f (i : ℕ) := 1/(t+i+1/2)
  have e (i : ℕ) (_ : i ∈ range (n+1)) : 1/(1+t+i)^2 ≤ f i - f (i+1) := by
    unfold f
    push_cast
    field_simp
    linarith
  have h := sum_le_sum e
  rw [sum_range_sub'] at h
  simp only [f, Nat.cast_zero, add_zero] at h
  unfold F₂
  exact (sub_le_self _ (by positivity)).trans (h.trans (sub_le_self _ (by positivity)))

theorem lower₂ (ht : 0 < t) :
    1/t - 1/(2*t^2) ≤ F₂ n t + (1/(n+1:ℝ) + t/(n+1:ℝ)^2) := by
  let f (i : ℕ) := 1/(t+i) - 1/(2*(t+i)^2)
  have e (i : ℕ) (_ : i ∈ range (n+1)) : f i - f (i+1) ≤ 1/(1+t+i)^2 := by
    unfold f
    push_cast
    rw [show 1+t+i = t+((i:ℝ)+1) by ring]
    field_simp
    linarith
  have h := sum_le_sum e
  rw [sum_range_sub'] at h
  have hf : f (n+1) ≤ 1/(n+1:ℝ) := by
    unfold f
    push_cast
    exact (sub_le_self _ (by positivity)).trans (one_div_le_one_div_of_le (by positivity)
      (le_add_of_nonneg_left ht.le))
  rw [show f 0 = 1/t-1/(2*t^2) by simp [f]] at h
  unfold F₂
  linarith

def approx (n : ℕ) (e t : ℝ) := F n t + e*(t^2/(2*(n+1:ℝ)) + t^3/(6*(n+1:ℝ)^2))
def approx₁ (n : ℕ) (e t : ℝ) := F₁ n t + e*(t/(n+1:ℝ) + t^2/(2*(n+1:ℝ)^2))
def approx₂ (n : ℕ) (e t : ℝ) := F₂ n t + e*(1/(n+1:ℝ) + t/(n+1:ℝ)^2)

variable (e c d : ℝ)
theorem ap1 (ht : 0 < t) : HasDerivAt (approx n e) (approx₁ n e t) t := by
  have h := hasDerivAt_id' t
  convert! (d₁ n ht.le).add ((((h.pow 2).div_const (2*(n+1:ℝ))).add
    ((h.pow 3).div_const (6*(n+1:ℝ)^2))).const_mul e) using 1
  unfold approx₁
  norm_num
  field_simp
  left
  ring

theorem ap2 (ht : 0 < t) : HasDerivAt (approx₁ n e) (approx₂ n e t) t := by
  have h := hasDerivAt_id' t
  convert! (d₂ n ht.le).add (((h.div_const (n+1:ℝ)).add
    ((h.pow 2).div_const (2*(n+1:ℝ)^2))).const_mul e) using 1
  unfold approx₂
  norm_num
  field_simp
  left
  trivial

def model (n : ℕ) (e c d x : ℝ) :=
  1 + log x + x * approx n e x⁻¹ + c * (x * log x) + d * x^2

def model₁ (n : ℕ) (e c d x : ℝ) :=
  x⁻¹ + approx n e x⁻¹ - approx₁ n e x⁻¹ / x + c * (log x + 1) + d * (2*x)

def model₂ (n : ℕ) (e c d x : ℝ) :=
  -1/x^2 + approx₂ n e x⁻¹ / x^3 + c / x + 2*d

theorem md1 (ht : 0 < t) : HasDerivAt (model n e c d) (model₁ n e c d t) t := by
  have h := hasDerivAt_id' t
  have h' := (ap1 n e (inv_pos.mpr ht)).comp t (h.inv ht.ne')
  convert! ((((Real.hasDerivAt_log ht.ne').const_add 1).add (h.mul h')).add
    ((h.mul (Real.hasDerivAt_log ht.ne')).const_mul c)).add ((h.pow 2).const_mul d) using 1
  simp only [model₁, Function.comp_apply]
  field_simp
  ring

theorem md2 (ht : 0 < t) : HasDerivAt (model₁ n e c d) (model₂ n e c d t) t := by
  have h := hasDerivAt_id' t
  have h' := (ap1 n e (inv_pos.mpr ht)).comp t (h.inv ht.ne')
  have h'' := (ap2 n e (inv_pos.mpr ht)).comp t (h.inv ht.ne')
  convert! ((((h.inv ht.ne').add h').sub (h''.div h ht.ne')).add
    (((Real.hasDerivAt_log ht.ne').add_const 1).const_mul c)).add
      ((h.const_mul 2).const_mul d) using 1
  simp only [model₂, Function.comp_apply]
  field_simp
  ring
end Barvinok.Shape

namespace Barvinok.Shape
open Real Finset Filter Set
open scoped Topology
def curve (c d x : ℝ) := B x + c * (x * log x) + d * x^2

theorem limit_model (e c d : ℝ) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n => model n e c d x) atTop (𝓝 (curve c d x)) := by
  have ht : Tendsto (fun n : ℕ => (n+1:ℝ)) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have aux : Tendsto (fun n : ℕ => approx n e x⁻¹) atTop (𝓝 (LG x⁻¹)) := by
    have h1 : Tendsto (fun n : ℕ => (x⁻¹)^2/(2*(n+1:ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Tendsto.const_mul_atTop (by norm_num) ht)
    have h2 : Tendsto (fun n : ℕ => (x⁻¹)^3/(6*(n+1:ℝ)^2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Tendsto.const_mul_atTop (by norm_num)
        ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp ht))
    simpa [approx, LG] using (limit_F (inv_pos.mpr hx).le).add ((h1.add h2).const_mul e)
  exact (((aux.const_mul x).const_add (1+log x)).add_const (c*(x*log x))).add_const (d*x^2)

theorem curve_concave {u c d : ℝ} (h : ∀ x ∈ Ioc 0 u, c + 2*d*x ≤ 1/(2+x)) :
    ConcaveOn ℝ (Ioc 0 u) (curve c d) := by
  have hm (n : ℕ) : ConcaveOn ℝ (Ioc 0 u) (model n 0 c d) := by
    refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Ioc 0 u)
      (fun x hx => (md1 n 0 c d hx.1).continuousAt.continuousWithinAt)
      (fun x hx => (md1 n 0 c d (interior_subset hx).1).hasDerivWithinAt)
      (fun x hx => (md2 n 0 c d (interior_subset hx).1).hasDerivWithinAt) ?_
    intro x hx
    have xp := (interior_subset hx).1
    have he := div_le_div_of_nonneg_right (upper₂ n (inv_pos.mpr xp)) (pow_nonneg xp.le 3)
    have hh := div_le_div_of_nonneg_right (h x (interior_subset hx)) xp.le
    simp only [model₂, approx₂, zero_mul, add_zero]
    have e : -1/x^2 + (1/(x⁻¹+1/2))/x^3 + c/x + 2*d =
        (c+2*d*x)/x - 1/(2+x)/x := by field_simp; ring
    linarith
  refine ⟨convex_Ioc 0 u, ?_⟩
  intro x hx y hy a b ha hb hab
  have hz : a • x + b • y ∈ Ioc 0 u := convex_Ioc 0 u hx hy ha hb hab
  exact le_of_tendsto_of_tendsto
    (((limit_model 0 c d hx.1).const_mul a).add ((limit_model 0 c d hy.1).const_mul b))
    (limit_model 0 c d hz.1) (Eventually.of_forall fun n => (hm n).2 hx hy ha hb hab)

theorem curve_convex : ConvexOn ℝ (Ioc 0 1) (curve (1/2) 0) := by
  have hm (n : ℕ) : ConvexOn ℝ (Ioc 0 1) (model n 1 (1/2) 0) := by
    refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Ioc 0 1)
      (fun x hx => (md1 n 1 (1/2) 0 hx.1).continuousAt.continuousWithinAt)
      (fun x hx => (md1 n 1 (1/2) 0 (interior_subset hx).1).hasDerivWithinAt)
      (fun x hx => (md2 n 1 (1/2) 0 (interior_subset hx).1).hasDerivWithinAt) ?_
    intro x hx
    have xp := (interior_subset hx).1
    have he := div_le_div_of_nonneg_right (lower₂ n (inv_pos.mpr xp)) (pow_nonneg xp.le 3)
    simp only [model₂, approx₂, one_mul, mul_zero, add_zero]
    have e : -1/x^2 + (1/x⁻¹ - 1/(2*(x⁻¹)^2))/x^3 + (1/2)/x = 0 := by field_simp; ring
    linarith
  refine ⟨convex_Ioc 0 1, ?_⟩
  intro x hx y hy a b ha hb hab
  have hz : a • x + b • y ∈ Ioc 0 (1:ℝ) := convex_Ioc 0 1 hx hy ha hb hab
  exact le_of_tendsto_of_tendsto (limit_model 1 (1/2) 0 hz.1)
    (((limit_model 1 (1/2) 0 hx.1).const_mul a).add ((limit_model 1 (1/2) 0 hy.1).const_mul b))
    (Eventually.of_forall fun n => (hm n).2 hx hy ha hb hab)
end Barvinok.Shape

namespace Barvinok.Shape
open Real Stirling Filter Set
open scoped Topology

theorem inv_limit : Tendsto (fun m : ℕ => (m:ℝ)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop

theorem curve_zero (c d : ℝ) : Tendsto (fun m : ℕ => curve c d (m:ℝ)⁻¹) atTop (𝓝 0) := by
  have he := (Real.continuous_mul_log.tendsto 0).comp inv_limit
  have hs := tendsto_stirlingSeq_sqrt_pi.log (by positivity : √π ≠ 0)
  have lim := ((inv_limit.mul (hs.add_const (log 2 / 2))).add
    (he.const_mul (c-1/2))).add ((inv_limit.pow 2).const_mul d)
  simp only [Function.comp_def, zero_mul, mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero] at lim
  apply lim.congr'
  filter_upwards [eventually_gt_atTop 0] with m hm
  have mp : 0 < (m:ℝ) := by exact_mod_cast hm
  rw [curve, B_inv_nat, log_stirlingSeq_formula, log_mul (by positivity) mp.ne',
    log_div mp.ne' (by positivity), log_exp, log_inv]
  field_simp
  ring

theorem curve_one (c : ℝ) : curve c 0 1 = 1 := by
  simp [curve, B, Gamma_add_one]

theorem sandwich {x : ℝ} (hx : 0 < x) (hu : x ≤ 1) :
    x - 1/3*(x * log x) ≤ B x ∧ B x ≤ x - 1/2*(x * log x) := by
  rcases hu.eq_or_lt with rfl | h1
  · simp [B, Gamma_add_one]
  have hc : ConcaveOn ℝ (Ioc 0 1) (curve (1/3) 0) := by
    apply curve_concave
    intro y hy
    have := hy.1
    rw [le_div_iff₀ (by positivity : 0 < 2+y)]
    linarith [hy.2]
  have h (c : ℝ) :
      Tendsto (fun m : ℕ => (curve c 0 x - curve c 0 (m:ℝ)⁻¹) * (1-x)) atTop
        (𝓝 (curve c 0 x * (1-x))) := by
    simpa using ((curve_zero c 0).const_sub (curve c 0 x)).mul_const (1-x)
  have k (c : ℝ) :
      Tendsto (fun m : ℕ => (curve c 0 1 - curve c 0 x) * (x - (m:ℝ)⁻¹)) atTop
        (𝓝 ((1-curve c 0 x)*x)) := by
    simpa [curve_one] using (inv_limit.const_sub x).const_mul (curve c 0 1 - curve c 0 x)
  have e : ∀ᶠ m : ℕ in atTop, (m:ℝ)⁻¹ ∈ Ioc 0 (1:ℝ) ∧ (m:ℝ)⁻¹ < x := by
    filter_upwards [eventually_gt_atTop 0, inv_limit.eventually (gt_mem_nhds hx)] with m hm hl
    exact ⟨⟨by positivity, hl.le.trans hu⟩, hl⟩
  have lo := le_of_tendsto_of_tendsto (k (1/3)) (h (1/3)) (by
    filter_upwards [e] with m hm
    exact (div_le_div_iff₀ (sub_pos.mpr h1) (sub_pos.mpr hm.2)).mp
      (hc.slope_anti_adjacent hm.1 ⟨one_pos,le_rfl⟩ hm.2 h1))
  have up := le_of_tendsto_of_tendsto (h (1/2)) (k (1/2)) (by
    filter_upwards [e] with m hm
    exact (div_le_div_iff₀ (sub_pos.mpr hm.2) (sub_pos.mpr h1)).mp
      (curve_convex.slope_mono_adjacent hm.1 ⟨one_pos,le_rfl⟩ hm.2 h1))
  unfold curve at lo up
  constructor <;> linarith

end Barvinok.Shape

namespace Barvinok.Shape
open Real Filter Set
open scoped Topology

theorem B_deriv {s : ℝ} (hs : 0 < s) : HasDerivAt B (deriv B s) s := by
  apply DifferentiableAt.hasDerivAt
  have hi := (hasDerivAt_id' s).differentiableAt
  have ht := (hi.inv hs.ne').const_add 1
  have hg : DifferentiableAt ℝ Gamma (1+s⁻¹) :=
    differentiableAt_Gamma fun m => ne_of_gt (by have := Nat.cast_nonneg (α := ℝ) m; linarith [inv_pos.mpr hs])
  have hc : DifferentiableAt ℝ (fun z : ℝ => Gamma (1+z⁻¹)) s := by
    apply DifferentiableAt.comp (g := Gamma) (f := fun z : ℝ => 1 + z⁻¹) s
    · exact hg
    · exact ht
  exact ((hi.log hs.ne').const_add 1).add (hi.mul (hc.log (Gamma_pos_of_pos (by positivity : 0 < 1+s⁻¹)).ne'))

theorem tangent {c d u s x : ℝ} (hs : s ∈ Ioc 0 u) (hx : x ∈ Ioc 0 u)
    (hh : ∀ z ∈ Ioc 0 u, c + 2*d*z ≤ 1/(2+z)) :
    curve c d x ≤ curve c d s + (deriv B s + c * (log s + 1) + 2*d*s) * (x-s) := by
  have hd : HasDerivAt (curve c d) (deriv B s + c * (log s + 1) + 2*d*s) s := by
    have h := hasDerivAt_id' s
    have hsp := hs.1
    convert! ((B_deriv hsp).add ((h.mul (Real.hasDerivAt_log hsp.ne')).const_mul c)).add
      ((h.pow 2).const_mul d) using 1
    field_simp
    ring
  rcases lt_trichotomy x s with h|h|h
  · have e := (curve_concave hh).le_slope_of_hasDerivAt hx hs h hd
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr h)] at e
    linarith
  · simp [h]
  · have e := (curve_concave hh).slope_le_of_hasDerivAt hs hx h hd
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr h)] at e
    linarith

theorem slope_upper {s : ℝ} (hs : 0 < s) (hu : s ≤ 1) : deriv B s * s ≤ B s := by
  have hl := curve_zero 0 0
  have hr := ((inv_limit.sub_const s).const_mul (deriv B s + 0 * (log s + 1) + 2*0*s)).const_add
    (curve 0 0 s)
  have e := le_of_tendsto_of_tendsto hl hr (by
    filter_upwards [eventually_gt_atTop 0, inv_limit.eventually (gt_mem_nhds hs)] with m hm he
    exact tangent ⟨hs, hu⟩ ⟨by positivity,he.le.trans hu⟩ (by
      intro z hz
      have := hz.1
      simp only [mul_zero, zero_mul, add_zero]
      positivity))
  simp only [curve] at e
  linarith
end Barvinok.Shape
