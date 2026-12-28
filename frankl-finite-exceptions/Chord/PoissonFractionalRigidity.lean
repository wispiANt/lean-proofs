module

public import Chord.PoissonBenchmarkEnvelope
public import Chord.PoissonChordSlope
public import Chord.PoissonContactMoment
public import Chord.PoissonMeanPerturbation

@[expose] public section

/-! A fractional Poisson benchmark tie fixes both adjacent quantiles.
The left mean variation then contradicts the finite envelope as soon
as the marked rounding moment inequalities hold. -/

open MeasureTheory Set Filter
open scoped Topology

namespace Chord

open IntensityApproximation

/-- The two cutoff moment comparisons for Poisson rounding. -/
def PoissonRoundingComparisons : Prop :=
  ∀ (P ν : Measure ℝ) [IsProbabilityMeasure P],
    Integrable (fun w : ℝ => w) ν → (∀ᵐ w ∂ν, w ∈ Ioc (0 : ℝ) 1) →
    PoissonSum P 1 ν id →
    ∀ (k : ℕ) (b L : ℝ), b < moment ν →
    (∀ᵐ w ∂ν, shiftedCutoff P b w = P.real (Iic b)-L*w) →
    let x := moment ν
    let V := ∫ w, w^2 ∂ν
    let p := P.real (Iic b)
    (x-b)*(p-poisCDF k x) ≤ (L-poissonSlope k x)*V ∧
      L*V ≤ poissonRoundingUpper k p x

set_option maxHeartbeats 430000 in
theorem poisson_fractional_lt_of_envelope_and_rounding (hfinite : FiniteChordEnvelope)
    (hround : PoissonRoundingComparisons) {P ν : Measure ℝ} [IsProbabilityMeasure P]
    (hν : Integrable (fun w : ℝ => w) ν) (hs : ∀ᵐ w ∂ν, w ∈ Ioc (0 : ℝ) 1)
    (hP : PoissonSum P 1 ν id) {c l : ℝ} (hc : 1 < c) (hl : 0 < l)
    {k : ℕ} (hk : 0 < k) {b f : ℝ} (hb : b = k+f) (hf : f ∈ Ioo 0 1)
    (hx : moment ν = c*(b+l)) :
    P.real (Iic b) < Vinf c l := by
  let x := moment ν
  let p := P.real (Iic b)
  let C := poissonChordLevel k (Ioo_subset_Ico_self hf)
  let A := poissonStar k (x-b)
  have hx₀ : 0 < x := by
    change 0 < moment ν
    rw [hx,hb]
    exact mul_pos (zero_lt_one.trans hc) (by linarith only [Nat.cast_nonneg (α := ℝ) k,hf.1,hl])
  have hxb : b < x := by
    have hb₀ : 0 ≤ b := hb ▸ add_nonneg (Nat.cast_nonneg _) hf.1.le
    have hh := mul_le_mul_of_nonneg_right hc.le hb₀
    have hcl := mul_pos (zero_lt_one.trans hc) hl
    change b < moment ν
    rw [hx,mul_add]
    rw [one_mul] at hh
    linarith only [hh,hcl]
  have hkB : (k : ℝ) < b := hb ▸ lt_add_of_pos_right _ hf.1
  have hA : A < Vinf c l := poissonStar_lt_benchmark_of_fractional hc hl hkB hx
  have hbench := poissonChordLevel_le_benchmark (k := k) hc.le hl hf (by simpa only [hb] using hx)
  have hC : C x ≤ Vinf c l := hbench.1
  have hE (Q ζ : Measure ℝ) [IsProbabilityMeasure Q]
      (hζ : Integrable (fun w : ℝ => w) ζ) (hsζ : ∀ᵐ w ∂ζ, w ∈ Ioc (0 : ℝ) 1)
      (hQ : PoissonSum Q 1 ζ id) (hbelow : b < moment ζ) :
      Q.real (Iic b) ≤ max (C (moment ζ)) (poissonStar k (moment ζ-b)) :=
    (poisson_cutoff_le_envelope hfinite hζ hsζ hQ hk (Ioo_subset_Ico_self hf) hb hbelow).1
  have hPle : p ≤ max (C x) A := hE P ν hν hs hP hxb
  have hPbench : p ≤ Vinf c l := hPle.trans (max_le hC hA.le)
  by_contra! h
  have hpV : p = Vinf c l := le_antisymm hPbench h
  have hcp : C x = p := by
    apply le_antisymm (hC.trans_eq hpV.symm)
    by_contra! hlt
    exact (max_lt hlt (hA.trans_eq hpV.symm)).not_ge hPle
  have hCv : C x = Vinf c l := hcp.trans hpV
  have hu0 : poisQuantile k p = c*((k : ℝ)+l) := by rw [← hcp]; exact (hbench.2 hCv).1
  have hv0 : poisQuantile (k+1) p = c*((k : ℝ)+1+l) := by rw [← hcp]; exact (hbench.2 hCv).2
  let u := poisQuantile k p
  let v := poisQuantile (k+1) p
  have hu : 0 < u := by dsimp only [u]; rw [hu0]; positivity
  have hku : (k : ℝ) ≤ u := by
    dsimp only [u]
    rw [hu0,mul_add]
    have hh := mul_le_mul_of_nonneg_right hc.le (Nat.cast_nonneg (α := ℝ) k)
    have hh' := mul_pos (zero_lt_one.trans hc) hl
    linarith only [hh,hh']
  have huv : u < v := by dsimp only [u,v]; rw [hu0,hv0]; linarith only [zero_lt_one.trans hc]
  have hux : u ≤ x := by
    dsimp only [u]
    rw [hu0,show x = c*(b+l) from hx,hb]
    exact mul_le_mul_of_nonneg_left (by linarith only [hf.1]) (zero_lt_one.trans hc).le
  have hspec := poissonChordLevel_spec (k := k) (Ioo_subset_Ico_self hf) hx₀
  have hpI : p ∈ Ioo 0 1 := hcp ▸ hspec.1
  have hXp : poissonChord k f p = x := hcp ▸ hspec.2
  have hMax (Q ζ : Measure ℝ) (hQp : IsProbabilityMeasure Q) (hζ : Integrable (fun w : ℝ => w) ζ)
      (hsζ : ∀ᵐ w ∂ζ, w ∈ Ioc (0 : ℝ) 1) (hζx : moment ζ = x)
      (hQ : PoissonSum Q 1 ζ id) : Q.real (Iic b) ≤ p := by
    let := hQp
    have hh := hE Q ζ hζ hsζ hQ (hζx.symm ▸ hxb)
    rw [hζx,hcp] at hh
    exact hh.trans (max_le le_rfl (hA.trans_eq hpV.symm).le)
  obtain ⟨L,_,hcontact⟩ := poisson_optimum_contact hν hs hx₀ zero_lt_one hP hMax
  let V := ∫ w, w^2 ∂ν
  obtain ⟨hL,hV⟩ := poisson_contact_slope_pos zero_le_one hν hs hP hcontact
    (by rw [one_mul]; exact hxb) hpI.1
  have hV₀ : 0 < V := by simpa only [one_mul] using hV
  obtain ⟨hround₁,hround₂⟩ := hround P ν hν hs hP k b L hxb hcontact
  have hcap : V ≤ x-(1-f)*(p-poisCDF k x)/poissonSlope k x := by
    have hj : (k : ℝ)+1-b = 1-f := by rw [hb]; ring
    have h₂ : L*V ≤ poissonSlope k x*x+(x-((k : ℝ)+1))*(p-poisCDF k x) := by
      change L*V ≤ x*poissonSlope k x+(x-((k : ℝ)+1))*(p-poisCDF k x) at hround₂
      rwa [mul_comm x (poissonSlope k x)] at hround₂
    exact rounding_variance_bound (V₀ := x) (poissonSlope_pos k hx₀) hj hround₁ h₂
  have hD := poisson_chord_inverse_slope_lt k hf hu hku huv hux (poisQuantile_spec k hpI).2
    (poisQuantile_spec (k+1) hpI).2 hL hV₀ (hb ▸ hxb) hround₂
    (by rw [← hb]; linarith only [hround₁]) hcap
  obtain ⟨a,ha,Fm,Fp,hFm,hFp,hDm,hDp,hvar⟩ :=
    poisson_mean_two_sided_variation hν hs hx₀ zero_lt_one hP hcontact
  let y (t : ℝ) := x-a*t
  let D := (1-f)/poissonSlope k u+f/poissonSlope (k+1) v
  let G (t : ℝ) := y t-poissonChord k f (Fm t)
  have hy : y 0 = x := by simp [y]
  have hG₀ : G 0 = 0 := by have hh : Fm 0 = p := hFm; rw [show G 0=y 0-poissonChord k f (Fm 0) from rfl,hy,hh,hXp,sub_self]
  have hyD : HasDerivAt y (-a) 0 := by
    simpa only [y,mul_one,id_eq] using (((hasDerivAt_id (0 : ℝ)).const_mul a).const_sub x)
  have hG : HasDerivWithinAt G (-a-(-D)*(L*a)) (Ici 0) 0 := by
    have hd : HasDerivAt (poissonChord k f) (-D) (Fm 0) := by
      rw [show Fm 0 = p from hFm]
      exact hasDerivAt_poissonChord k f hpI
    exact hyD.hasDerivWithinAt.sub (hd.comp_hasDerivWithinAt 0 hDm)
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < G t := by
    have hD' : 1 < D*L := (div_lt_iff₀ hL).mp hD
    have hGpos : 0 < -a-(-D)*(L*a) := by nlinarith only [mul_pos (sub_pos.mpr hD') ha]
    have hslope := hasDerivWithinAt_iff_tendsto_slope.mp hG
    rw [show Ici (0 : ℝ) \ {0} = Ioi 0 by ext t; simp [lt_iff_le_and_ne,ne_comm]] at hslope
    filter_upwards [hslope.eventually (Ioi_mem_nhds hGpos),self_mem_nhdsWithin] with t ht ht₀
    change 0 < slope G 0 t at ht
    rw [slope_def_field,sub_zero,hG₀,sub_zero] at ht
    exact (div_pos_iff_of_pos_right (mem_Ioi.mp ht₀)).mp ht
  have hyc : Continuous y := continuous_const.sub (continuous_const.mul continuous_id)
  have hbNear : ∀ᶠ t in 𝓝[>] (0 : ℝ), b < y t :=
    (hyc.continuousAt.eventually (Ioi_mem_nhds (hy.symm ▸ hxb))).filter_mono nhdsWithin_le_nhds
  have hFn : Tendsto Fm (𝓝[>] (0 : ℝ)) (𝓝 p) := by
    rw [← show Fm 0 = p from hFm]
    exact hDm.continuousWithinAt.mono Ioi_subset_Ici_self
  have hPNear := hFn.eventually (isOpen_Ioo.mem_nhds hpI)
  have hANear : ∀ᶠ t in 𝓝[>] (0 : ℝ), poissonStar k (y t-b) < Fm t := by
    have hEach (j : Fin (k+1)) : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        poisCDF j.val ((j.val : ℝ)+(y t-b)) < Fm t := by
      have hCont : Continuous (fun t => poisCDF j.val ((j.val : ℝ)+(y t-b))) := by unfold poisCDF y; fun_prop
      have ht : Tendsto (fun t => poisCDF j.val ((j.val : ℝ)+(y t-b))) (𝓝[>] (0 : ℝ))
          (𝓝 (poisCDF j.val ((j.val : ℝ)+(x-b)))) := by
        rw [← hy]
        exact hCont.continuousAt.mono_left nhdsWithin_le_nhds
      have hj : poisCDF j.val ((j.val : ℝ)+(x-b)) < p :=
        (le_poissonStar (Nat.le_of_lt_succ j.isLt) (x-b)).trans_lt (hA.trans_eq hpV.symm)
      exact (ht.prodMk_nhds hFn).eventually (isOpen_lt continuous_fst continuous_snd |>.mem_nhds hj)
    filter_upwards [Filter.eventually_all.2 hEach] with t ht
    obtain ⟨j,hjk,he⟩ := exists_poissonStar_rank k (y t-b)
    rw [he]
    exact ht ⟨j,Nat.lt_succ_of_le hjk⟩
  have hdom : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 1 := Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨t,ht,hGt,hby,hpt,hat⟩ := (hdom.and (hpos.and (hbNear.and (hPNear.and hANear)))).exists
  obtain ⟨Q,_,ζ,_,hQp,_,hζ,_,hsζ,_,hm,_,hQ,_,hcut,_⟩ := hvar t (Ioo_subset_Icc_self ht)
  let := hQp
  have hmy : moment ζ = y t := by simpa only [one_mul,y] using hm
  have hh := hE Q ζ hζ hsζ hQ (hmy.symm ▸ hby)
  rw [hcut,hmy] at hh
  have hCstrict : C (y t) < Fm t := by
    obtain ⟨hCp,hCX⟩ := poissonChordLevel_spec (k := k) (Ioo_subset_Ico_self hf)
      (((Nat.cast_nonneg (α := ℝ) k).trans_lt hkB).trans hby)
    by_contra! hnot
    have hXle := (poissonChord_strictAntiOn (k := k) (Ioo_subset_Ico_self hf)).antitoneOn hpt hCp hnot
    rw [hCX] at hXle
    exact (sub_pos.mp hGt).not_ge hXle
  exact (max_lt hCstrict hat).not_ge hh

end Chord
