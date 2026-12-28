module

public import Joined.Recover.WidthDeviationGeometry
public import Joined.Recover.WidthLeftStep
public import Joined.Recover.WidthReference
public import Joined.Recover.WidthRightStep
public import Joined.Recover.WidthTailLimit

@[expose] public section

open Filter Finset
open scoped Topology

namespace Window.Recover

private theorem feasible_atom_mem_of_pos {a : Parameters} {j : ℕ}
    (h : 0 < feasibleAtom a j) : j ∈ feasibleWidths a := by
  by_contra hn
  simp [feasibleAtom,hn] at h

set_option maxHeartbeats 1200000 in
/-- Distant pure-width atoms have vanishing total mass relative to the
peak, for every fixed positive relative separation. -/
theorem width_concentration : Stmt_10_2 := by
  intro s hb hd ρ hρ hρ'
  norm_num only [Nat.cast_ofNat] at hρ'
  obtain ⟨C₁,hC₁,hl⟩ := width_left_step
  obtain ⟨C₂,hC₂,hr⟩ := width_right_step
  obtain ⟨hLv,hL,hW⟩ := width_deviation_divergence s hb hd
  obtain ⟨hvp,hv,_⟩ := width_deviation_scale s hb hd
  let c := widthContraction ρ
  let u := ρ/64
  let gap := u-Real.log (1+u)
  have hc : 0 < c := width_contraction_pos hρ
  have hcu : c ≤ ρ/32 := min_le_left _ _
  have hgap : 0 < gap := by
    have hu : 0 < u := by dsimp [u]; positivity
    have h := Real.log_lt_sub_one_of_pos (by positivity : 0 < 1+u) (by linarith : 1+u ≠ 1)
    dsimp [gap]
    linarith
  have hrR : Tendsto (fun i => ((s.params i).r : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hb.2.1
  have hR₀ := hb.2.1.eventually (eventually_ge_atTop 44)
  have hR₁ := hrR.eventually (eventually_ge_atTop (32/ρ))
  have hR₂ := hrR.eventually (eventually_ge_atTop (1+8/ρ))
  have hL₀ := hL.eventually (eventually_ge_atTop 40)
  have hL₁ := hL.eventually (eventually_ge_atTop (18*C₁))
  have hL₂ := hL.eventually (eventually_ge_atTop (18*C₂))
  have hw₀ := hW.eventually (eventually_ge_atTop (2/ρ))
  have hLV₁ := hLv.eventually (eventually_ge_atTop (8*C₁*(4*Real.exp 3+9)/ρ))
  have hLV₂ := hLv.eventually (eventually_ge_atTop (152*C₂/(ρ/32)))
  have hLV₃ := hL.eventually (eventually_ge_atTop (1520*C₂/(gap/4)))
  have hvt : Tendsto (fun i => 2*(s.params i).ϑ^2) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (hv.pow 2)
  have hLV₄ := hvt.eventually_lt_const (show 0 < gap/2 by positivity)
  let D (i : ℕ) := ⌊ρ*(s.params i).W⌋₊
  have hBoth : ∀ᶠ i in atTop, let a := s.params i
      (distantAtomMass a ρ ≤ 2*(Real.exp (-(c*a.ϑ^2)))^(D i)*peakAtom a/
        (1-Real.exp (-(c*a.ϑ^2)))) ∧ ρ/2*a.W ≤ D i := by
    filter_upwards [width_eventually_geometry s hb hd,hR₀,hR₁,hR₂,hL₀,hL₁,hL₂,
      hw₀,hLV₁,hLV₂,hLV₃,hLV₄,hv.eventually_lt_const (show (0 : ℝ) < 1/4 by norm_num)]
      with i hgeom hr0 hr1 hr2 hL0 hL1 hL2 hW0 hB1 hB2 hB3 hB4 hv4
    let a := s.params i
    obtain ⟨hn,hnr,hdn,hw,hvp,hv1⟩ := hgeom
    have ha : a.Valid := (hb.1 i).1
    have hu : 0 ≤ a.u := (hb.1 i).2.2.1
    change a.n ≤ a.r*a.d at hn
    change 2*a.d ≤ a.n at hdn
    change 44 ≤ a.r at hr0
    have hdp : 0 < a.d := by
      have ht := ha.2.1
      have htn := ha.2.2
      by_contra! h
      have h' : a.d=0 := by omega
      simp [h'] at hn
      omega
    change 0 < a.ϑ at hvp
    change a.ϑ < 1/4 at hv4
    have hW' : 2 ≤ ρ*a.W := by
      have h := (div_le_iff₀ hρ).mp hW0
      linarith only [h,mul_comm ρ a.W]
    have hrR : (44 : ℝ) ≤ a.r := by exact_mod_cast hr0
    have hrl : 32/(a.r : ℝ)^2 ≤ ρ := by
      have h := (div_le_iff₀ hρ).mp hr1
      rw [div_le_iff₀ (by positivity : 0 < (a.r : ℝ)^2)]
      have hh := mul_le_mul_of_nonneg_left
        (show (a.r : ℝ) ≤ (a.r : ℝ)^2 by nlinarith only [hrR,sq_nonneg ((a.r : ℝ)-44)]) hρ.le
      nlinarith only [h,hh]
    have hrr : 1/((a.r : ℝ)-1) ≤ ρ/8 := by
      have hh : 8/ρ ≤ (a.r : ℝ)-1 := by linarith only [hr2]
      have h := (div_le_iff₀ hρ).mp hh
      rw [div_le_iff₀ (by linarith only [hrR])]
      nlinarith only [h]
    have hB1' := (div_le_iff₀ hρ).mp hB1
    have hB2' := (div_le_iff₀ (show 0 < ρ/32 by positivity)).mp hB2
    have hB3' := (div_le_iff₀ (show 0 < gap/4 by positivity)).mp hB3
    let q := Real.exp (-(c*a.ϑ^2))
    have hq : q < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos hc (sq_pos_of_pos hvp)))
    have hq0 : 0 ≤ q := (Real.exp_pos _).le
    have hleft (j : ℕ) (hj : j < a.d) (hwidth : (width a (j+1) : ℝ) ≤ (1-ρ)*a.w) :
        feasibleAtom a j ≤ q*feasibleAtom a (j+1) := by
      have hwpos : 0 ≤ a.w := by unfold Parameters.w Parameters.W Parameters.lam; positivity
      have hwidth' : 2*width a (j+1) ≤ a.n := by
        exact_mod_cast (show (2 : ℝ)*width a (j+1) ≤ a.n by
          nlinarith only [hwidth,hw,mul_nonneg hρ.le hwpos])
      have hMem : j+1 ∈ feasibleWidths a :=
        mem_filter.mpr ⟨mem_range.mpr (by omega),by omega⟩
      have hCut : a.t+a.d+(a.r-1)*(j+1) ≤ a.n := by
        have h := Nat.mul_le_mul_right (j+1) (Nat.sub_le a.r 1)
        unfold width at hwidth'
        omega
      have hPos := (feasible_atom_pos_iff a (by omega) (j+1)).mpr ⟨by omega,hCut⟩
      have hPos' := feasible_atom_support a (by omega) (by omega : j ≤ j+1) hPos
      have hMem' := feasible_atom_mem_of_pos hPos'
      simp only [feasibleAtom,ite_eq_left hMem,ite_eq_left hMem'] at hPos hPos' ⊢
      have hh := hl a j ρ ha hu hdp hj (by omega) hPos' hPos (by omega) hρ hρ'.le hrl
        hL0 hvp hv4.le hL1 (by nlinarith only [hB1']) hwidth
      have hle : Real.exp (-(ρ/8*a.ϑ^2)) ≤ q := by
        apply Real.exp_le_exp.mpr
        have h := mul_le_mul_of_nonneg_right (show c ≤ ρ/8 by linarith only [hcu,hρ]) (sq_nonneg a.ϑ)
        linarith only [h]
      exact hh.trans (mul_le_mul_of_nonneg_right hle hPos.le)
    have hright (j : ℕ) (hj : j < a.d) (hwidth : (1+ρ)*a.w ≤ (width a j : ℝ)) :
        feasibleAtom a (j+1) ≤ q*feasibleAtom a j := by
      by_cases h : 0 < feasibleAtom a (j+1)
      · have hMem := feasible_atom_mem_of_pos h
        have h' := feasible_atom_support a (by omega) (by omega : j ≤ j+1) h
        have hMem' := feasible_atom_mem_of_pos h'
        simp only [feasibleAtom,ite_eq_left hMem,ite_eq_left hMem'] at h h' ⊢
        exact hr a j ρ ha hu hdp hj (mem_filter.mp hMem).2 h' h hr0 hρ hρ'.le hrr
          hL0 hvp hv4.le hL2 (by nlinarith only [hB2']) (by simpa only [gap,u,mul_comm ((s.params i).lam)] using hB3') hB4.le hwidth
      · have hzero : feasibleAtom a (j+1)=0 := le_antisymm (not_lt.mp h) (feasible_atom_nonneg a _)
        rw [hzero]
        exact mul_nonneg hq0 (feasible_atom_nonneg a _)
    have hh := width_reference_bound a ha hn hnr hw ρ q hρ hρ'.le hW' hvp hv1 hq0 hq hleft hright
    refine ⟨hh.1,?_⟩
    change (ρ/2)*a.W ≤ (D i : ℝ)
    rw [div_mul_eq_mul_div]
    exact hh.2
  exact width_tail_limit s hb hd ρ c (ρ/2) hc (by positivity) D
    (hBoth.mono fun _ h => h.2) (hBoth.mono fun _ h => h.1)

end Window.Recover
