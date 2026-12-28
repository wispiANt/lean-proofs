module

public import Joined.Recover.LogWidthScale

@[expose] public section

open Filter
open scoped Topology

namespace Window.Recover

theorem eventually_log_width_geometry (s : Sequence) (hb : s.Base)
    (hLam : Tendsto (fun i => (s.params i).lam) atTop atTop) :
    (∀ᶠ i in atTop, let a := s.params i
      0 < a.ϑ ∧ a.ϑ ≤ 1 ∧ (a.t : ℝ) ≤ a.w ∧ a.w ≤ (a.n : ℝ)/2) ∧
    Tendsto (fun i => (s.params i).W) atTop atTop := by
  have hGeom : ∀ᶠ i in atTop, let a := s.params i
      0 < a.ϑ ∧ a.ϑ ≤ 1 ∧ (a.t : ℝ) ≤ a.w ∧ a.w ≤ (a.n : ℝ)/2 := by
    filter_upwards [hb.2.2.eventually_lt_const (by norm_num : (0 : ℝ) < 1/2),
      eventually_bridge_scale s hb] with i hθ hBridge
    let a := s.params i
    obtain ⟨ha,_,hu,hN,_,_,_⟩ := hb.1 i
    change 2*a.d+a.r-3 < a.N₀ at hN
    change a.θ < 1/2 at hθ
    have hVar := width_tilt_compare a ha hu (by omega) (by linarith only [hθ])
    have hd : 0 < a.d := by
      have hp : 0 < a.p := hBridge.1
      by_contra! h
      have hd₀ : a.d = 0 := by omega
      simp [Parameters.p,hd₀] at hp
    obtain ⟨hn,ht,_,hv,hw,_,hwn⟩ := width_center_identities a ha hu hd
    have hv₁ : a.ϑ ≤ 1 := by linarith only [hVar.2.2,hθ]
    refine ⟨hv,hv₁,?_,hwn⟩
    rw [hw]
    exact le_div_self ht.le hv hv₁
  refine ⟨hGeom,tendsto_atTop_mono' atTop ?_ hLam⟩
  filter_upwards [hGeom,hLam.eventually (eventually_ge_atTop 0)] with i hg hi
  change (s.params i).lam ≤ (s.params i).lam/(s.params i).ϑ
  exact le_div_self hi hg.1 hg.2.1

theorem log_width_beta_tendsto (s : Sequence) (hb : s.Base)
    (hLam : Tendsto (fun i => (s.params i).lam) atTop atTop)
    (hZ : BigO (fun i => (s.params i).Zsq) (fun i => Real.log (s.params i).lam))
    (hW : BigO (fun i => Real.log (s.params i).W) (fun i => Real.log (s.params i).lam)) :
    Tendsto (fun i => Real.log (s.params i).W/(s.params i).lam*(1+(s.params i).Z)^2)
      atTop (𝓝 0) := by
  obtain ⟨A,hA,hAevent⟩ := hZ
  obtain ⟨B,hB,hBevent⟩ := hW
  have hw := (eventually_log_width_geometry s hb hLam).2
  have hBound : ∀ᶠ i in atTop, let a := s.params i
      0 ≤ Real.log a.W/a.lam*(1+a.Z)^2 ∧
        Real.log a.W/a.lam*(1+a.Z)^2 ≤
          2*B*(1+A)*((Real.log a.lam)^2/a.lam) := by
    filter_upwards [hAevent,hBevent,hw.eventually (eventually_ge_atTop 1),
      hLam.eventually (eventually_ge_atTop (Real.exp 1))] with i hZi hWi hWi₀ hLi
    let a := s.params i
    have hL : 0 < a.lam := (Real.exp_pos _).trans_le hLi
    have hLog : 1 ≤ Real.log a.lam := by
      simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hLi
    have hlog₀ : 0 ≤ Real.log a.W := Real.log_nonneg hWi₀
    have hz₀ : 0 ≤ a.Zsq := by
      obtain ⟨ha,_,hu,_,_,_,_⟩ := hb.1 i
      have hp₀ : 0 ≤ a.p := by unfold Parameters.p; positivity
      have hd : a.d ≤ a.n := (Nat.le_add_left _ _).trans ha.2.2
      have ht : 1 ≤ a.t := ha.2.1
      have htd : a.t + a.d ≤ a.n := ha.2.2
      have hNp : 0 < a.n := by omega
      have hp₁ : a.p ≤ 1 := by
        unfold Parameters.p
        apply (div_le_one (show (0 : ℝ) < a.n by exact_mod_cast hNp)).mpr
        exact_mod_cast hd
      have hu' : (0 : ℝ) ≤ a.u := by exact_mod_cast hu
      unfold Parameters.Zsq
      positivity
    have hZ₀ : 0 ≤ a.Z := Real.sqrt_nonneg _
    have hZ₂ : a.Z^2 = a.Zsq := Real.sq_sqrt hz₀
    change |a.Zsq| ≤ A*|Real.log a.lam| at hZi
    change |Real.log a.W| ≤ B*|Real.log a.lam| at hWi
    rw [abs_of_nonneg hz₀,abs_of_nonneg (zero_le_one.trans hLog)] at hZi
    rw [abs_of_nonneg hlog₀,abs_of_nonneg (zero_le_one.trans hLog)] at hWi
    have hZbd : (1+a.Z)^2 ≤ 2*(1+A)*Real.log a.lam := by
      nlinarith only [hZ₂,hZi,hLog,sq_nonneg (a.Z-1)]
    refine ⟨by positivity,?_⟩
    have hh := mul_le_mul (div_le_div_of_nonneg_right hWi hL.le) hZbd (sq_nonneg _) (by positivity)
    refine hh.trans_eq ?_
    ring
  have hT := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp hLam
  have hT' : Tendsto (fun i => 2*B*(1+A)*((Real.log (s.params i).lam)^2/(s.params i).lam))
      atTop (𝓝 0) := by
    simpa only [Function.comp_apply,one_mul,add_zero,mul_zero] using hT.const_mul (2*B*(1+A))
  exact squeeze_zero' (hBound.mono fun _ h => h.1) (hBound.mono fun _ h => h.2) hT'

end Window.Recover
