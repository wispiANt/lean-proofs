module

public import Joined.Recover.WidthDeviationScale
public import Joined.Recover.WidthGeometry

@[expose] public section

open Filter
open scoped Topology

namespace Window.Recover

/-- Both λ and λϑ diverge under the deviation hypothesis. -/
theorem width_deviation_divergence (s : Sequence) (hb : s.Base) (hd : DeviationRegime s) :
    Tendsto (fun i => (s.params i).lam*(s.params i).ϑ) atTop atTop ∧
    Tendsto (fun i => (s.params i).lam) atTop atTop ∧
    Tendsto (fun i => (s.params i).W) atTop atTop := by
  obtain ⟨hvp,hv,hdev⟩ := width_deviation_scale s hb hd
  have hsmall := hv.eventually_lt_const (Real.exp_pos (-1))
  have hl : Tendsto (fun i => (s.params i).lam*(s.params i).ϑ) atTop atTop := by
    apply tendsto_atTop_mono' atTop _ hdev
    filter_upwards [hsmall,hvp,hdev.eventually (eventually_ge_atTop 1)] with i hs hp hq
    change (s.params i).lam*(s.params i).ϑ/Real.log (1/(s.params i).ϑ) ≤ _
    let v := (s.params i).ϑ
    change v < Real.exp (-1) at hs
    change 0 < v at hp
    have hlog : 1 ≤ Real.log (1/v) := by
      have hh : Real.exp 1 ≤ 1/v := by
        rw [le_div_iff₀ hp]
        have h := mul_le_mul_of_nonneg_left hs.le (Real.exp_pos 1).le
        rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at h
        exact h
      have h := Real.log_le_log (Real.exp_pos _) hh
      simpa using h
    have hq₁ : 0 ≤ (s.params i).lam*v := by
      have hh : 1 ≤ (s.params i).lam*v/Real.log (1/v) := hq
      have h := (le_div_iff₀ (show 0 < Real.log (1/v) by linarith)).mp hh
      linarith
    exact div_le_self hq₁ hlog
  have hL : Tendsto (fun i => (s.params i).lam) atTop atTop := by
    apply tendsto_atTop_mono' atTop _ hl
    filter_upwards [hv.eventually_lt_const (show (0 : ℝ) < 1 by norm_num),
      hl.eventually (eventually_ge_atTop 0),hvp] with i hi₁ hi₂ hpi
    have hi : 0 ≤ (s.params i).lam := nonneg_of_mul_nonneg_left hi₂ hpi
    exact mul_le_of_le_one_right hi hi₁.le
  refine ⟨hl,hL,?_⟩
  apply tendsto_atTop_mono' atTop _ hL
  filter_upwards [hv.eventually_lt_const (show (0 : ℝ) < 1 by norm_num),
    hL.eventually (eventually_ge_atTop 0),hvp] with i hi hi₂ hpi
  exact le_div_self hi₂ hpi hi.le

/-- The geometric size hypotheses for the reference widths hold eventually
and can be made uniform in the fixed relative separation. -/
theorem width_eventually_geometry (s : Sequence) (hb : s.Base) (hd : DeviationRegime s) :
    ∀ᶠ i in atTop, let a := s.params i
      a.n ≤ a.r*a.d ∧ 16*a.r ≤ a.n ∧ 2*a.d ≤ a.n ∧ a.w ≤ (a.n : ℝ)/2 ∧ 0 < a.ϑ ∧ a.ϑ ≤ 1/2 := by
  obtain ⟨hvp,hv,_⟩ := width_deviation_scale s hb hd
  obtain ⟨_,hL,_⟩ := width_deviation_divergence s hb hd
  filter_upwards [hvp,hv.eventually_lt_const (show (0 : ℝ) < 1/2 by norm_num),
    hL.eventually (eventually_ge_atTop 16), hb.2.1.eventually (eventually_ge_atTop 4),
    hb.2.2.eventually_lt_const (show (0 : ℝ) < 1 by norm_num)] with i hpv hv1 hl hri htlt
  let a := s.params i
  obtain ⟨ha,_,hu,_,_,_,_⟩ := hb.1 i
  change a.Valid at ha
  change 0 ≤ a.u at hu
  have hn : a.n ≤ a.r*a.d := by
    change 0 ≤ (a.r : ℤ)*a.d-a.n at hu
    exact_mod_cast (show (a.n : ℤ) ≤ (a.r : ℤ)*a.d by omega)
  have ht : a.t ≤ a.n := by have := ha.2.2; omega
  have hR : (0 : ℝ) < a.r := by exact_mod_cast (by have := ha.1; omega : 0 < a.r)
  have hnr : 16*a.r ≤ a.n := by
    have hh := (le_div_iff₀ hR).mp (show 16 ≤ (a.t : ℝ)/a.r from hl)
    exact (by exact_mod_cast hh : 16*a.r ≤ a.t).trans ht
  have hdpos : 0 < a.d := by
    by_contra! h
    have h' : a.d=0 := by omega
    have ht' := ha.2.1
    simp [h'] at hn
    omega
  have hN : (0 : ℝ) < a.N₀ := by
    exact_mod_cast (show 0 < a.n-a.t from Nat.sub_pos_of_lt (by have := ha.2.2; omega))
  have he : a.θ*a.N₀ = (a.r : ℝ)*a.d-a.N₀ := by
    have hc : (a.N₀ : ℝ)+a.t = a.n := by exact_mod_cast Nat.sub_add_cancel ht
    unfold Parameters.θ
    rw [div_mul_cancel₀ _ hN.ne']
    unfold Parameters.u
    push_cast
    linarith
  have hrd : a.r*a.d ≤ 2*a.n := by
    have h := mul_le_mul_of_nonneg_right (show a.θ ≤ 1 from htlt.le) hN.le
    have hNn : (a.N₀ : ℝ) ≤ a.n := by exact_mod_cast Nat.sub_le a.n a.t
    exact_mod_cast (show (a.r : ℝ)*a.d ≤ 2*a.n by linarith only [he,h,hNn])
  have h2d : 2*a.d ≤ a.n := by
    change 4 ≤ a.r at hri
    have h := Nat.mul_le_mul_right a.d hri
    omega
  exact ⟨hn,hnr,h2d,(width_center_identities a ha hu hdpos).2.2.2.2.2.2,hpv,hv1.le⟩

end Window.Recover
