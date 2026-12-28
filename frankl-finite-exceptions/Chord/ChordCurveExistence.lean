module

public import Chord.TiltJDeficit
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Chord.ChordKernelCondition
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

/-! Existence and uniqueness of the finite kernel level curve. -/

open Set MeasureTheory Filter
open scoped Topology

namespace Chord

open AnalyticKernel

private theorem halfKernel_le_exp_div {a s : ℝ} (ha : 0 < a) (hs : 0 ≤ s) :
    halfKernel a s ≤ Real.exp (a*s)/a := by
  unfold halfKernel
  have h₁ : Continuous (fun r : ℝ => Real.exp (a*r)*(1-Real.exp (-r))) := by fun_prop
  have h₂ : Continuous (fun r : ℝ => Real.exp (a*r)) := by fun_prop
  have h := intervalIntegral.integral_mono_on (μ := volume) hs
    (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _)
    (fun r _ => mul_le_of_le_one_right (Real.exp_pos _).le (by linarith only [Real.exp_pos (-r)]))
  rw [exp_integral ha.ne'] at h
  have hh : (Real.exp (a*s)-1)/a ≤ Real.exp (a*s)/a :=
    div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) ha.le
  simpa only [mul_zero,Real.exp_zero] using h.trans hh

theorem halfJ_ge_pole {d : ℕ} {a q v : ℝ} (ha : 0 < a) (hv : 0 < v)
    (hq : q < 1+(d : ℝ)*a) :
    (v/(1+v/a)^(d+1))/(1+(d : ℝ)*a-q) ≤ halfJ d a q v := by
  let γ := q-1-(d : ℝ)*a
  have hγ : γ < 0 := by dsimp [γ]; linarith only [hq]
  have hI := integrableOn_halfKernel_power (d := d+1) ha.le hv
    (show a+q-1 < ((d+1 : ℕ) : ℝ)*a by push_cast; nlinarith only [hq])
  let C := v/(1+v/a)^(d+1)
  have hC : 0 < C := by unfold C; positivity
  have hI' : IntegrableOn (fun s : ℝ => C*Real.exp (γ*s)) (Ioi (0 : ℝ)) :=
    (integrableOn_exp_mul_Ioi hγ 0).const_mul C
  have hp (s : ℝ) (hs : s ∈ Ioi 0) :
      C*Real.exp (γ*s) ≤ v*Real.exp ((a+q-1)*s)/(1+v*halfKernel a s)^(d+1) := by
    have hExp : 1 ≤ Real.exp (a*s) := Real.one_le_exp_iff.mpr (mul_nonneg ha.le hs.le)
    have hN : 0 < 1+v*halfKernel a s := by
      have h := halfKernel_nonneg a hs.le
      positivity
    have hN' : 1+v*halfKernel a s ≤ (1+v/a)*Real.exp (a*s) := by
      have hh := mul_le_mul_of_nonneg_left (halfKernel_le_exp_div ha hs.le) hv.le
      rw [add_mul,one_mul]
      rw [show v*(Real.exp (a*s)/a) = v/a*Real.exp (a*s) by ring] at hh
      linarith only [hExp,hh]
    have hB : v*Real.exp ((a+q-1)*s)/((1+v/a)*Real.exp (a*s))^(d+1) ≤
        v*Real.exp ((a+q-1)*s)/(1+v*halfKernel a s)^(d+1) :=
      div_le_div_of_nonneg_left (mul_nonneg hv.le (Real.exp_pos _).le) (pow_pos hN _)
      (pow_le_pow_left₀ hN.le hN' (d+1))
    apply le_trans ?_ hB
    apply le_of_eq
    rw [mul_pow,← Real.exp_nat_mul]
    have hex : Real.exp ((a+q-1)*s) =
        Real.exp (((d+1 : ℕ) : ℝ)*(a*s))*Real.exp (γ*s) := by
      rw [← Real.exp_add]
      congr 1
      dsimp [γ]
      push_cast
      ring
    rw [hex]
    unfold C
    field_simp [Real.exp_ne_zero,show (1+v/a : ℝ) ≠ 0 by positivity]
  have hh := integral_mono_ae hI' hI
    ((ae_restrict_mem (μ := volume) measurableSet_Ioi).mono hp)
  rw [integral_const_mul,integral_exp_mul_Ioi hγ 0,mul_zero,Real.exp_zero] at hh
  have he : C * (-1/γ) = (v/(1+v/a)^(d+1))/(1+(d : ℝ)*a-q) := by
    unfold C γ
    rw [show q-1-(d : ℝ)*a = -(1+(d : ℝ)*a-q) by ring,div_neg,neg_div,neg_neg,div_eq_mul_inv]
    ring
  rw [he] at hh
  exact hh

private theorem continuousAt_halfJ_deficit {d : ℕ} {a q v : ℝ}
    (ha : 0 < a) (hv : 0 < v) (hq : q < 1+(d : ℝ)*a) :
    ContinuousAt (fun z => halfJ d a z v) q := by
  obtain ⟨B,hqB,hB⟩ := exists_between hq
  let μ := volume.restrict (Ioi (0 : ℝ))
  let N (s : ℝ) := (1+v*halfKernel a s)^(d+1)
  let F (r s : ℝ) := v*Real.exp ((a+r-1)*s)/N s
  have hN (s : ℝ) (hs : 0 < s) : 0 < N s := by
    have hh := halfKernel_nonneg a hs.le
    unfold N
    positivity
  have hNK : Continuous (halfKernel a) := by
    unfold halfKernel
    have h : Continuous (fun r : ℝ => Real.exp (a*r)*(1-Real.exp (-r))) := by fun_prop
    exact intervalIntegral.continuous_primitive (fun x y => h.intervalIntegrable x y) 0
  have hNm : Measurable N := by unfold N; fun_prop
  have hMeas : ∀ᶠ r in 𝓝 q, AEStronglyMeasurable (F r) μ :=
    Eventually.of_forall fun r => by
      unfold F
      exact (show Measurable (fun s : ℝ => v*Real.exp ((a+r-1)*s)/N s) by fun_prop).aestronglyMeasurable
  have hInt : Integrable (F B) μ := integrableOn_halfKernel_power ha.le hv
    (by push_cast; linarith only [hB])
  have hbound : ∀ᶠ r in 𝓝 q, ∀ᵐ s ∂μ, ‖F r s‖ ≤ F B s := by
    filter_upwards [Iio_mem_nhds hqB] with r hr
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with s hs
    rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg hv.le (Real.exp_pos _).le) (hN s hs).le)]
    apply div_le_div_of_nonneg_right _ (hN s hs).le
    apply mul_le_mul_of_nonneg_left _ hv.le
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith only [mem_Iio.mp hr]) hs.le)
  have hlim : ∀ᵐ s ∂μ, Tendsto (fun r => F r s) (𝓝 q) (𝓝 (F q s)) :=
    ae_of_all _ fun s => by
      have h : Continuous (fun r => F r s) := by unfold F; fun_prop
      exact h.continuousAt
  exact tendsto_integral_filter_of_dominated_convergence (F B) hMeas hbound hInt hlim

noncomputable def curveDeficitInterval (d : ℕ) (m : ℝ) : Set ℝ :=
  Ioo (-(d : ℝ)*(1-m)) (1+(d : ℝ)*m)

theorem chordTiltRatio_continuousOn_deficit {d : ℕ} {m v : ℝ}
    (hm : m ∈ Ioo (0 : ℝ) 1) (hv : 0 < v) :
    ContinuousOn (fun δ => chordTiltRatio d m δ v) (curveDeficitInterval d m) := by
  intro δ hδ
  have hp : 1-δ < 1+(d : ℝ)*(1-m) := by linarith only [hδ.1]
  have h₁ := (continuousAt_halfJ_deficit (sub_pos.mpr hm.2) hv hp).comp
    (f := fun r : ℝ => 1-r) (continuous_const.sub continuous_id).continuousAt
  have h₂ := continuousAt_halfJ_deficit hm.1 hv hδ.2
  have hn : 0 < halfJ d m δ v := halfJ_pos hm.1.le hv
    (by push_cast; linarith only [hδ.2])
  exact (h₁.div h₂ hn.ne').continuousWithinAt

theorem exists_chordTiltRatio_gt_near_lower {d : ℕ} {m v δ₀ L : ℝ}
    (hm : m ∈ Ioo (0 : ℝ) 1) (hv : 0 < v) (hδ₀ : δ₀ ∈ curveDeficitInterval d m)
    (hL : 0 < L) :
    ∃ δ ∈ curveDeficitInterval d m, δ < δ₀ ∧ L < chordTiltRatio d m δ v := by
  let a := 1-m
  let C := v/(1+v/a)^(d+1)
  let lo := -(d : ℝ)*a
  let N := halfJ d m δ₀ v
  let ε := min ((δ₀-lo)/2) (C/(L*N+1))
  have ha : 0 < a := sub_pos.mpr hm.2
  have hC : 0 < C := by unfold C; positivity
  have hN : 0 < N := halfJ_pos hm.1.le hv (by push_cast; linarith only [hδ₀.2])
  have hε : 0 < ε := lt_min (half_pos (sub_pos.mpr hδ₀.1)) (by positivity)
  have hε₁ := min_le_left ((δ₀-lo)/2) (C/(L*N+1))
  have hε₂ := min_le_right ((δ₀-lo)/2) (C/(L*N+1))
  have hδ : lo+ε < δ₀ := by change ε ≤ (δ₀-lo)/2 at hε₁; linarith only [hε,hε₁]
  have hδS : lo+ε ∈ curveDeficitInterval d m :=
    ⟨lt_add_of_pos_right _ hε,hδ.trans hδ₀.2⟩
  refine ⟨lo+ε,hδS,hδ,?_⟩
  have hδP : 1-(lo+ε) < 1+(d : ℝ)*a := by dsimp [lo]; linarith only [hε]
  have hp := halfJ_ge_pole (d := d) ha hv hδP
  change C/(1+(d : ℝ)*a-(1-(lo+ε))) ≤ _ at hp
  rw [show 1+(d : ℝ)*a-(1-(lo+ε)) = ε by dsimp [lo]; ring] at hp
  have hden : 0 < halfJ d m (lo+ε) v := halfJ_pos hm.1.le hv
    (by push_cast; linarith only [hδS.2])
  have hmon : halfJ d m (lo+ε) v ≤ N :=
    (halfJ_strict_mono_q hm.1.le hv hδ (by push_cast; linarith only [hδ₀.2])).le
  have hcomp : L*N+1 ≤ C/ε := by
    apply (le_div_iff₀ hε).mpr
    have he := (le_div_iff₀ (show 0 < L*N+1 by positivity)).mp hε₂
    simpa only [mul_comm] using he
  unfold chordTiltRatio
  apply (lt_div_iff₀ hden).mpr
  exact ((mul_le_mul_of_nonneg_left hmon hL.le).trans_lt
    (lt_add_one _)).trans_le (hcomp.trans hp)

theorem existsUnique_chordTiltRatio_level {d : ℕ} (hd : 0 < d) {m v L : ℝ}
    (hm : m ∈ Ioo (0 : ℝ) 1) (hv : 0 < v) (hL : 0 < L) :
    ∃! δ, δ ∈ curveDeficitInterval d m ∧ chordTiltRatio d m δ v = L := by
  let δ₀ := (-(d : ℝ)*(1-m)+(1+(d : ℝ)*m))/2
  have hgap : -(d : ℝ)*(1-m) < 1+(d : ℝ)*m := by
    have h : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    linarith only [h]
  have hδ₀ : δ₀ ∈ curveDeficitInterval d m :=
    ⟨by dsimp [δ₀]; linarith only [hgap],by dsimp [δ₀]; linarith only [hgap]⟩
  obtain ⟨l,hl,hl₀,hl'⟩ := exists_chordTiltRatio_gt_near_lower hm hv hδ₀ hL
  have hm' : 1-m ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hm.2,sub_lt_self _ hm.1⟩
  have hδ₀' : 1-δ₀ ∈ curveDeficitInterval d (1-m) := by
    simp only [curveDeficitInterval,mem_Ioo,sub_sub_cancel]
    constructor <;> linarith only [hδ₀.1,hδ₀.2]
  obtain ⟨z,hz,hz₀,hz'⟩ :=
    exists_chordTiltRatio_gt_near_lower hm' hv hδ₀' (inv_pos.mpr hL)
  let r := 1-z
  have hr : r ∈ curveDeficitInterval d m := by
    have hh := hz.1
    change -(d : ℝ)*(1-(1-m)) < z at hh
    rw [sub_sub_cancel] at hh
    exact ⟨by dsimp [r]; linarith only [hz.2],by dsimp [r]; linarith only [hh]⟩
  have hlr : l ≤ r := hl₀.le.trans (by dsimp [r]; linarith only [hz₀])
  have hr' : chordTiltRatio d m r v < L := by
    have hn := halfJ_pos (d := d) hm.1.le hv
      (show m+r-1 < ((d+1 : ℕ) : ℝ)*m by push_cast; linarith only [hr.2])
    have hp := halfJ_pos (d := d) hm'.1.le hv
      (show 1-m+z-1 < ((d+1 : ℕ) : ℝ)*(1-m) by push_cast; linarith only [hz.2])
    unfold chordTiltRatio at hz' ⊢
    rw [sub_sub_cancel] at hz'
    have he := (lt_div_iff₀ hp).mp hz'
    have he' := mul_lt_mul_of_pos_left he hL
    rw [← mul_assoc, mul_inv_cancel₀ hL.ne',one_mul] at he'
    dsimp [r]
    rw [sub_sub_cancel]
    exact (div_lt_iff₀ hn).mpr he'
  have hsub : Icc l r ⊆ curveDeficitInterval d m :=
    fun _ hx => ⟨hl.1.trans_le hx.1,hx.2.trans_lt hr.2⟩
  have hR := (chordTiltRatio_continuousOn_deficit hm hv).mono hsub
  obtain ⟨δ,hδ,hval⟩ := intermediate_value_Icc' hlr hR
    (show L ∈ Icc (chordTiltRatio d m r v) (chordTiltRatio d m l v) from ⟨hr'.le,hl'.le⟩)
  refine ⟨δ,⟨hsub hδ,hval⟩,fun ε hε => ?_⟩
  have hmono : StrictAntiOn (fun t => chordTiltRatio d m t v) (curveDeficitInterval d m) := by
    intro x hx y hy hxy
    exact J_ratio_strict_antitone_deficit hm.1 hm.2 hv hxy
      (by push_cast; linarith only [hx.1]) (by push_cast; linarith only [hy.2])
  exact hmono.injOn hε.1 (hsub hδ) (hε.2.trans hval.symm)

end Chord
