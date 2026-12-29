module
public import Critical.Binomial
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open ProbabilityTheory MeasureTheory Filter Topology Real
namespace Critical

def φ := gaussianPDFReal 0 1

theorem phi_pos (x : ℝ) : 0 < φ x := gaussianPDFReal_pos _ _ _ one_ne_zero

theorem phi_cont : Continuous φ := by
  unfold φ
  rw [gaussianPDFReal_def]
  fun_prop

private theorem Phi_sub_le {x y : ℝ} (h : x ≤ y) :
    Φ y - Φ x = ∫ t in x..y, φ t := by
  rw [Φ,Φ,cdf_eq_real,cdf_eq_real,← measureReal_sdiff (Set.Iic_subset_Iic.mpr h) measurableSet_Iic,
    show Set.Iic y \ Set.Iic x = Set.Ioc x y by ext; simp [and_comm],
    Measure.real,gaussianReal_apply_eq_integral _ one_ne_zero,
    ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg 0 1)),
    intervalIntegral.integral_of_le h]
  rfl

theorem Phi_sub (x y : ℝ) : Φ y - Φ x = ∫ t in x..y, φ t := by
  rcases le_total x y with h|h
  · exact Phi_sub_le h
  rw [intervalIntegral.integral_symm,← Phi_sub_le h,neg_sub]

theorem Phi_deriv (x : ℝ) : HasDerivAt Φ (φ x) x := by
  have d := intervalIntegral.integral_hasDerivAt_right (phi_cont.intervalIntegrable 0 x)
    phi_cont.stronglyMeasurable.stronglyMeasurableAtFilter phi_cont.continuousAt
  convert d.add_const (Φ 0) using 1
  funext y
  rw [← Phi_sub,sub_add_cancel]

theorem Phi_cont : Continuous Φ := continuous_iff_continuousAt.mpr fun x => (Phi_deriv x).continuousAt

theorem Phi_strict : StrictMono Φ := strictMono_of_deriv_pos fun x => by
  rw [(Phi_deriv x).deriv]
  exact phi_pos x

theorem Phi_mem (x : ℝ) : Φ x ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨(cdf_nonneg (gaussianReal 0 1) (x-1)).trans_lt (Phi_strict (by linarith : x-1 < x)),
   (Phi_strict (by linarith : x < x+1)).trans_le (cdf_le_one _ _)⟩

theorem Phi_inv {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) : Φ (Function.invFun Φ x) = x := by
  obtain ⟨a,ha⟩ := ((tendsto_cdf_atBot (gaussianReal 0 1)).eventually (gt_mem_nhds hx.1)).exists
  obtain ⟨b,hb⟩ := ((tendsto_cdf_atTop (gaussianReal 0 1)).eventually (lt_mem_nhds hx.2)).exists
  exact Function.invFun_eq (intermediate_value_univ a b Phi_cont ⟨ha.le,hb.le⟩)

namespace Binomial
variable {q : ℝ}

def cdfAt (q : ℝ) (n : ℕ) (x : ℝ) := (law q n (scaled q n)).real (Set.Iic x)

theorem fixed (hq : q ∈ Set.Ioo (0 : ℝ) 1) (x : ℝ) :
    Tendsto (fun n => cdfAt q n x) atTop (𝓝 (Φ x)) := by
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  have h := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' (weak hq)
    (E := Set.Iic x) (by rw [frontier_Iic]; change gaussianReal 0 1 {x} = 0; exact measure_singleton _)
  rw [Φ,cdf_eq_real]
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h

theorem moving (hq : q ∈ Set.Ioo (0 : ℝ) 1) {x : ℕ → ℝ} {c : ℝ}
    (h : Tendsto x atTop (𝓝 c)) :
    Tendsto (fun n => cdfAt q n (x n)) atTop (𝓝 (Φ c)) := by
  have mono (n) : Monotone (cdfAt q n) := by
    have := law_prob hq n (scaled q n)
    exact fun _ _ le => measureReal_mono (Set.Iic_subset_Iic.mpr le)
  apply tendsto_order.mpr
  constructor
  · intro b hb
    obtain ⟨a,e,ha⟩ := ((eventually_mem_nhdsWithin (s := Set.Iio c) (a := c)).and
      ((Phi_cont.continuousWithinAt (x := c) (s := Set.Iio c)).tendsto.eventually (lt_mem_nhds hb))).exists
    filter_upwards [h.eventually (lt_mem_nhds (show a < c from e)),
      (fixed hq a).eventually (lt_mem_nhds ha)] with n hn hm
    exact hm.trans_le (mono n hn.le)
  intro b hb
  obtain ⟨a,e,ha⟩ := ((eventually_mem_nhdsWithin (s := Set.Ioi c) (a := c)).and
    ((Phi_cont.continuousWithinAt (x := c) (s := Set.Ioi c)).tendsto.eventually (gt_mem_nhds hb))).exists
  filter_upwards [h.eventually (gt_mem_nhds (show c < a from e)),
    (fixed hq a).eventually (gt_mem_nhds ha)] with n hn hm
  exact (mono n hn.le).trans_lt hm

end Binomial
end Critical
