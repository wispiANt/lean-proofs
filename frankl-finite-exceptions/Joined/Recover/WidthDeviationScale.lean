module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Joined.Recover.Statements

@[expose] public section

open Filter
open scoped Topology

namespace Window.Recover

/-- The two positive tilts are comparable once θ is small. -/
theorem width_tilt_compare (a : Parameters) (ha : a.Valid) (hu : 0 ≤ a.u)
    (hn : 0 < a.N₀) (hθ : a.θ ≤ 1) :
    0 < a.θ ∧ a.θ/2 ≤ a.ϑ ∧ a.ϑ ≤ 2*a.θ := by
  have ht : (0 : ℝ) < a.t := by exact_mod_cast (by have := ha.2.1; omega : 0 < a.t)
  have hN : (0 : ℝ) < a.N₀ := by exact_mod_cast hn
  have hut : (0 : ℝ) ≤ a.u := by exact_mod_cast hu
  have htn : a.t ≤ a.n := by have := ha.2.2; omega
  have hEq : (a.N₀ : ℝ)+a.t=a.n := by exact_mod_cast Nat.sub_add_cancel htn
  have hnR : (0 : ℝ) < a.n := by linarith
  have hθN : a.θ*a.N₀=(a.t : ℝ)+a.u := div_mul_cancel₀ _ hN.ne'
  have hϑn : a.ϑ*a.n=(a.t : ℝ)+a.t+a.u := div_mul_cancel₀ _ hnR.ne'
  have hθp : 0 < a.θ := by unfold Parameters.θ; positivity
  have hNn : (a.n : ℝ) ≤ 2*a.N₀ := by
    have h := mul_le_mul_of_nonneg_right hθ hN.le
    linarith only [h,hθN,hEq,hut]
  refine ⟨hθp,?_,?_⟩
  · rw [Parameters.ϑ,le_div_iff₀ hnR]
    have h := mul_le_mul_of_nonneg_left hNn hθp.le
    nlinarith only [h,hθN,ht]
  · rw [Parameters.ϑ,div_le_iff₀ hnR]
    have h := mul_le_mul_of_nonneg_left (show (a.N₀ : ℝ) ≤ a.n by linarith) hθp.le
    nlinarith only [h,hθN,hut]

/-- Convert the deviation hypothesis to the tilt used by the local window. -/
theorem width_deviation_scale (s : Sequence) (hb : s.Base) (hd : DeviationRegime s) :
    (∀ᶠ i in atTop, 0 < (s.params i).ϑ) ∧
    Tendsto (fun i => (s.params i).ϑ) atTop (𝓝 0) ∧
    Tendsto (fun i => (s.params i).lam*(s.params i).ϑ/
      Real.log (1/(s.params i).ϑ)) atTop atTop := by
  have hθ := hb.2.2
  have hcmp : ∀ᶠ i in atTop, let a := s.params i
      0 < a.θ ∧ a.θ/2 ≤ a.ϑ ∧ a.ϑ ≤ 2*a.θ := by
    filter_upwards [hθ.eventually_lt_const (show (0 : ℝ) < 1 by norm_num)] with i hi
    obtain ⟨ha,_,hu,hN,_,_,_⟩ := hb.1 i
    exact width_tilt_compare _ ha hu (by omega) hi.le
  have hvp : ∀ᶠ i in atTop, 0 < (s.params i).ϑ :=
    hcmp.mono fun _ h => (by linarith only [h.1,h.2.1])
  have hv : Tendsto (fun i => (s.params i).ϑ) atTop (𝓝 0) := by
    have h₂ : Tendsto (fun i => 2*(s.params i).θ) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul hθ
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₂
      (hvp.mono fun _ h => h.le) (hcmp.mono fun _ h => h.2.2)
  refine ⟨hvp,hv,?_⟩
  have hd' : Tendsto (fun i => (s.params i).lam*(s.params i).θ/
      Real.log (1/(s.params i).θ)) atTop atTop := hd
  have hquarter := Tendsto.atTop_div_const (show 0 < (4 : ℝ) by norm_num) hd'
  apply tendsto_atTop_mono' atTop _ hquarter
  filter_upwards [hcmp,hvp,hv.eventually_lt_const (show (0 : ℝ) < 1 by norm_num),
    hθ.eventually_lt_const (show (0 : ℝ) < 1/2 by norm_num)] with i hc hp hv1 hθ1
  let a := s.params i
  change 0 < a.θ ∧ a.θ/2 ≤ a.ϑ ∧ a.ϑ ≤ 2*a.θ at hc
  change 0 < a.ϑ at hp
  change a.ϑ < 1 at hv1
  change a.θ < 1/2 at hθ1
  have ht : (0 : ℝ) < a.t := by exact_mod_cast (show 0 < a.t from (hb.1 i).1.2.1)
  have hr : (0 : ℝ) < a.r := by exact_mod_cast (by have := (hb.1 i).1.1; dsimp [a]; omega : 0 < a.r)
  have hLam : 0 ≤ a.lam := by unfold Parameters.lam; positivity
  have hlog₁ : 0 < Real.log (1/a.θ) := Real.log_pos (by rw [lt_div_iff₀ hc.1,one_mul]; linarith)
  have hlog₂ : 0 < Real.log (1/a.ϑ) := Real.log_pos (by rwa [lt_div_iff₀ hp,one_mul])
  have hlog₃ : Real.log (1/a.ϑ) ≤ 2*Real.log (1/a.θ) := by
    have hh : 1/a.ϑ ≤ 2*(1/a.θ) := by
      rw [← mul_div_assoc, mul_one,div_le_div_iff₀ hp hc.1]
      linarith only [hc.2.1]
    have hh' := Real.log_le_log (by positivity : 0 < 1/a.ϑ) hh
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (ne_of_gt (one_div_pos.mpr hc.1))] at hh'
    have hh'' : Real.log 2 ≤ Real.log (1/a.θ) :=
      Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hc.1]; linarith)
    linarith only [hh',hh'']
  change (a.lam*a.θ/Real.log (1/a.θ))/4 ≤ a.lam*a.ϑ/Real.log (1/a.ϑ)
  rw [div_div,div_le_div_iff₀ (by positivity) hlog₂]
  have h := mul_le_mul hlog₃ (show a.θ ≤ 2*a.ϑ by linarith only [hc.2.1])
    hc.1.le (show 0 ≤ 2*Real.log (1/a.θ) by positivity)
  have hh := mul_le_mul_of_nonneg_left h hLam
  nlinarith only [hh]

end Window.Recover
