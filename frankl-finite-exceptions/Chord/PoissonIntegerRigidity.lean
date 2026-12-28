module

public import Chord.PoissonIntegerEnvelope
public import Chord.PoissonJPositive
public import Chord.PoissonContactMoment
public import Chord.PoissonMeanPerturbation
public import Chord.PoissonTiltLemma

@[expose] public section

/-! At an integer cutoff, equality with the Poisson benchmark forces
unit jumps. The positive tilt integral suffices at these cutoffs. -/

open Filter MeasureTheory Set
open scoped Topology

namespace Chord

open IntensityApproximation

private theorem poisCDF_earlier_rank_lt_benchmark {c l : ℝ} (hc : 1 < c)
    (hl : 0 < l) {j k : ℕ} (hjk : j < k) {x : ℝ} (hx : x = c*((k : ℝ)+l)) :
    poisCDF j ((j : ℝ)+(x-k)) < Vinf c l := by
  have hc₀ := zero_lt_one.trans hc
  have hgap := mul_pos (sub_pos.mpr hc) (sub_pos.mpr (Nat.cast_lt.mpr hjk : (j : ℝ) < k))
  have h : c*((j : ℝ)+l) < (j : ℝ)+(x-k) := by rw [hx]; nlinarith only [hgap]
  have hcj : 0 ≤ c*((j : ℝ)+l) := by positivity
  exact (poisCDF_strictAntiOn j (mem_Ici.mpr hcj) (mem_Ici.mpr (hcj.trans h.le)) h).trans_le
    (le_ciSup (poisson_benchmark_bddAbove hc₀ hl) j)

theorem poisson_integer_rigidity
    {P ν : Measure ℝ} [IsProbabilityMeasure P] (hν : Integrable (fun w : ℝ => w) ν)
    (hs : ∀ᵐ w ∂ν, w ∈ Ioc (0 : ℝ) 1) (hP : PoissonSum P 1 ν id)
    {c l : ℝ} (hc : 1 < c) (hl : 0 < l) {k : ℕ}
    (hx : moment ν = c*((k : ℝ)+l)) (hp : P.real (Iic (k : ℝ)) = Vinf c l) :
    ∀ᵐ w ∂ν, w = 1 := by
  let x := moment ν
  let b : ℝ := k
  let p := P.real (Iic b)
  have hxb : b < x := by
    have hh := mul_le_mul_of_nonneg_right hc.le (Nat.cast_nonneg (α := ℝ) k)
    rw [one_mul] at hh
    have hp := mul_pos (zero_lt_one.trans hc) hl
    change b < moment ν
    rw [hx,mul_add]
    linarith only [hh,hp]
  have hx₀ := (Nat.cast_nonneg (α := ℝ) k).trans_lt hxb
  have hEnvelope (Q ζ : Measure ℝ) [IsProbabilityMeasure Q]
      (hζ : Integrable (fun w : ℝ => w) ζ) (hsζ : ∀ᵐ w ∂ζ, w ∈ Ioc (0 : ℝ) 1)
      (hQ : PoissonSum Q 1 ζ id) (hbelow : b < moment ζ) :
      Q.real (Iic b) ≤ max (poisCDF k (moment ζ)) (poissonStar k (moment ζ-b)) := by
    exact (poisson_integer_cutoff_le_star hζ hsζ hQ hbelow).trans (le_max_right _ _)
  have hpmax := hEnvelope P ν hν hs hP hxb
  have hB : poisCDF k x ≤ p := by
    change poisCDF k (moment ν) ≤ P.real (Iic (k : ℝ))
    rw [hx,hp]
    exact le_ciSup (poisson_benchmark_bddAbove (zero_lt_one.trans hc) hl) k
  have hEarly (j : ℕ) (hj : j < k) : poisCDF j ((j : ℝ)+(x-b)) < p := by
    change poisCDF j ((j : ℝ)+(moment ν-k)) < P.real (Iic (k : ℝ))
    rw [hp]
    exact poisCDF_earlier_rank_lt_benchmark hc hl hj hx
  have he : p = poisCDF k x := by
    obtain ⟨j,hjk,hS⟩ := exists_poissonStar_rank k (x-b)
    by_contra h
    have hlt : poisCDF k x < p := hB.lt_of_ne (Ne.symm h)
    have hs' : poissonStar k (x-b) < p := by
      rw [hS]
      rcases hjk.eq_or_lt with hej | hj
      · subst j
        change poisCDF k ((k : ℝ)+(x-(k : ℝ))) < p
        rw [show (k : ℝ)+(x-(k : ℝ)) = x by ring]
        exact hlt
      · exact hEarly j hj
    exact (max_lt hlt hs').not_ge hpmax
  have hpI : p ∈ Ioo 0 1 := he.symm ▸ poisCDF_mem_Ioo k hx₀
  by_contra hn
  have hMax (Q ζ : Measure ℝ) (hQp : IsProbabilityMeasure Q) (hζ : Integrable (fun w : ℝ => w) ζ)
      (hsζ : ∀ᵐ w ∂ζ, w ∈ Ioc (0 : ℝ) 1) (heζ : moment ζ = x) (hQ : PoissonSum Q 1 ζ id) :
      Q.real (Iic b) ≤ p := by
    let := hQp
    have hh := hEnvelope Q ζ hζ hsζ hQ (heζ.symm ▸ hxb)
    rw [heζ] at hh
    apply hh.trans (max_le hB ?_)
    obtain ⟨j,hjk,hS⟩ := exists_poissonStar_rank k (x-b)
    rw [hS]
    rcases hjk.eq_or_lt with hej | hj
    · subst j
      change poisCDF k ((k : ℝ)+(x-(k : ℝ))) ≤ p
      rw [show (k : ℝ)+(x-(k : ℝ)) = x by ring]
      exact hB
    · exact (hEarly j hj).le
  obtain ⟨L,_,hC⟩ := poisson_optimum_contact hν hs hx₀ zero_lt_one hP hMax
  obtain ⟨hL,hv⟩ := poisson_contact_slope_pos zero_le_one hν hs hP hC
    (by rw [one_mul]; exact hxb) hpI.1
  let v := ∫ w, w^2 ∂ν
  have hv₀ : 0 < v := by simpa only [one_mul] using hv
  have hνsq : Integrable (fun w : ℝ => w^2) ν :=
    hν.mono_nonneg (measurable_id.pow_const 2).aestronglyMeasurable (ae_of_all _ fun _ => sq_nonneg _)
      (hs.mono fun _ hw => by simpa [pow_two] using mul_le_mul_of_nonneg_left hw.2 hw.1.le)
  have hvx : v ≤ x := integral_mono_ae hνsq hν
    (hs.mono fun _ hw => by simpa [pow_two] using mul_le_mul_of_nonneg_left hw.2 hw.1.le)
  have hJ := (poisson_tilt_J_strict hν hs hP hL hC hn hv₀ hxb hpI.1 hpI.2).1
  have hJ' := hJ.trans_le (poissonJ_positive_mono_variance (sub_pos.mpr hxb) hv₀ hvx)
  have hD := poissonSlope_pos k hx₀
  have hLD : poissonSlope k x < L := by
    change p/L < ∫ s in Ioi 0, poissonJIntegrand (x-(k : ℝ)) x s at hJ'
    rw [poissonJ_positive_eq_benchmark k hxb,← he] at hJ'
    exact (mul_lt_mul_iff_of_pos_left hpI.1).mp ((div_lt_div_iff₀ hL hD).mp hJ')
  obtain ⟨a,ha,Fm,Fp,hFm,hFp,hDm,hDp,hvar⟩ :=
    poisson_mean_two_sided_variation hν hs hx₀ zero_lt_one hP hC
  let y (t : ℝ) := x-a*t
  let G (t : ℝ) := Fm t-poisCDF k (y t)
  have hy : y 0 = x := by simp [y]
  have hdB : HasDerivAt (fun t => poisCDF k (y t)) (poissonSlope k x*a) 0 := by
    have ht := ((hasDerivAt_id (0 : ℝ)).const_mul a).const_sub x
    have h := (poisCDF_hasDerivAt k (y 0)).comp 0 ht
    simpa only [hy,Function.comp_def,mul_one,neg_mul_neg,poissonSlope] using h
  have hDG : HasDerivWithinAt G ((L-poissonSlope k x)*a) (Ici 0) 0 := by
    have hh := hDm.sub hdB.hasDerivWithinAt
    rwa [← sub_mul] at hh
  have hG₀ : G 0 = 0 := by simp [G,hy,hFm,he,p,b]
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < G t := by
    have hslope := (hasDerivWithinAt_iff_tendsto_slope.mp hDG)
    rw [show Ici (0 : ℝ) \ {0} = Ioi 0 by ext t; simp [lt_iff_le_and_ne,ne_comm]] at hslope
    have hg : 0 < (L-poissonSlope k x)*a := mul_pos (sub_pos.mpr hLD) ha
    filter_upwards [hslope.eventually (Ioi_mem_nhds hg),self_mem_nhdsWithin] with t ht ht₀
    change 0 < slope G 0 t at ht
    rw [slope_def_field,sub_zero,hG₀,sub_zero] at ht
    exact (div_pos_iff_of_pos_right (mem_Ioi.mp ht₀)).mp ht
  have hyc : Continuous y := continuous_const.sub (continuous_const.mul continuous_id)
  have hbnear : ∀ᶠ t in 𝓝[>] (0 : ℝ), b < y t :=
    (hyc.continuousAt.eventually (Ioi_mem_nhds (hy.symm ▸ hxb))).filter_mono nhdsWithin_le_nhds
  have hStarNear : ∀ᶠ t in 𝓝[>] (0 : ℝ), poissonStar k (y t-b) ≤ poisCDF k (y t) := by
    have hEach (j : Fin k) : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        poisCDF j.val ((j.val : ℝ)+(y t-b)) < poisCDF k (y t) := by
      have hCon₁ : Continuous (fun t => poisCDF j.val ((j.val : ℝ)+(y t-b))) := by unfold poisCDF y; fun_prop
      have hCon₂ : Continuous (fun t => poisCDF k (y t)) := by unfold poisCDF y; fun_prop
      have hz : poisCDF j.val ((j.val : ℝ)+(y 0-b)) < poisCDF k (y 0) := by
        rw [hy,← he]
        exact hEarly j.val j.isLt
      exact ((hCon₁.continuousAt.prodMk hCon₂.continuousAt).eventually
        (isOpen_lt continuous_fst continuous_snd |>.mem_nhds hz)).filter_mono nhdsWithin_le_nhds
    filter_upwards [Filter.eventually_all.2 hEach] with t ht
    obtain ⟨j,hjk,hS⟩ := exists_poissonStar_rank k (y t-b)
    rw [hS]
    rcases hjk.eq_or_lt with hej | hj
    · subst j
      change poisCDF k ((k : ℝ)+(y t-k)) ≤ poisCDF k (y t)
      rw [show (k : ℝ)+(y t-(k : ℝ)) = y t by ring]
    · exact (ht ⟨j,hj⟩).le
  obtain ⟨t,ht,hGt,hbelow,hS⟩ := ((show ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 1 from Ioo_mem_nhdsGT zero_lt_one).and
    (hpos.and (hbnear.and hStarNear))).exists
  obtain ⟨Q,_,ζ,_,hQp,_,hζ,_,hsζ,_,hm,_,hQ,_,hcut,_⟩ := hvar t (Ioo_subset_Icc_self ht)
  let := hQp
  have hmy : moment ζ = y t := by simpa only [one_mul,y] using hm
  have hh := hEnvelope Q ζ hζ hsζ hQ (hmy.symm ▸ hbelow)
  rw [hcut,hmy,max_eq_left hS] at hh
  exact (sub_pos.mp hGt).not_ge hh

end Chord
