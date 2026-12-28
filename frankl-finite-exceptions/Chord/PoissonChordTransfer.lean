module

public import Chord.PoissonQuantile
public import Chord.ChordLevel

@[expose] public section

/-! A finite chord envelope passes to the Poisson law at the closed
cutoff. The rare-jump approximants preserve the total mean exactly. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace Chord

open PoissonApproximation IntensityApproximation

/-- The finite bounds required in the Poisson transfer, in level-set form.
The second alternative is the stronger large-deficit chord bound. -/
def FiniteChordEnvelope : Prop :=
  ∀ (d k : ℕ) (hk : k+1 < d) (hd : 7 ≤ d) (ρ : Measure ℝ) [IsProbabilityMeasure ρ],
    (∀ᵐ y ∂ρ, y ∈ Icc (0 : ℝ) 1) → ∀ {f x p : ℝ},
    0 < k → f ∈ Ico 0 1 → p ∈ Ioo 0 1 →
    x = (d : ℝ)*(∫ y, y ∂ρ) → x < (d : ℝ) → (k : ℝ)+f < x →
    ((∀ j ≤ k, binCDF d j (((j : ℝ)+(x-((k : ℝ)+f)))/(d : ℝ)) ≤ p) ∨
      (1 ≤ x-((k : ℝ)+f) ∧ f*(1+1/(d : ℝ)) > 2*((k : ℝ)+f+1)/(d : ℝ))) →
    (1-f)*binQuantile (show k < d by omega) p+f*binQuantile hk p ≤ x →
    iidLowerTail d ρ ((k : ℝ)+f) ≤ p

noncomputable def poissonChord (k : ℕ) (f p : ℝ) : ℝ :=
  (1-f)*poisQuantile k p+f*poisQuantile (k+1) p

private theorem tendsto_binCDF_total (j : ℕ) (x : ℝ) :
    Tendsto (fun d : ℕ => binCDF d j (x/(d : ℝ))) atTop (𝓝 (poisCDF j x)) := by
  apply tendsto_binCDF _ j
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with d hd
  exact (mul_div_cancel₀ x (Nat.cast_pos.mpr hd : 0 < (d : ℝ)).ne').symm

set_option maxHeartbeats 430000 in
theorem poisson_cutoff_le_of_chord_margin (hfinite : FiniteChordEnvelope)
    {P ν : Measure ℝ} [IsProbabilityMeasure P] (hν : Integrable (fun w : ℝ => w) ν)
    (hs : ∀ᵐ w ∂ν, w ∈ Ioc (0 : ℝ) 1) (hP : PoissonSum P 1 ν id)
    {k : ℕ} (hk : 0 < k) {f b p : ℝ} (hf : f ∈ Ico 0 1) (hb : b = k+f)
    (hp : p ∈ Ioo 0 1) (hbelow : b < moment ν)
    (hstar : (∀ j ≤ k, poisCDF j ((j : ℝ)+(moment ν-b)) < p) ∨ 1 < moment ν-b)
    (hchord : poissonChord k f p < moment ν) :
    P.real (Iic b) ≤ p := by
  let x := moment ν
  let g (s : ℝ) := f+s
  let B (s : ℝ) := (k : ℝ)+g s
  have hB0 : B 0 = b := by simp [B,g,hb]
  have hBc : Continuous B := by dsimp [B,g]; fun_prop
  have hXc : Continuous (fun s : ℝ => poissonChord k (g s) p) := by
    unfold poissonChord g
    fun_prop
  have hsmall : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      g s < 1 ∧ B s < x ∧ poissonChord k (g s) p < x := by
    have hg : Continuous g := continuous_const.add continuous_id
    refine ((hg.continuousAt.eventually (Iio_mem_nhds (by simpa [g] using hf.2))).and
      ((hBc.continuousAt.eventually (Iio_mem_nhds (by rwa [hB0]))).and
        (hXc.continuousAt.eventually (Iio_mem_nhds (by simpa [g] using hchord))))).filter_mono
          nhdsWithin_le_nhds
  have hsmall' : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      (∀ j ≤ k, poisCDF j ((j : ℝ)+(x-B s)) < p) ∨ 1 < x-B s := by
    rcases hstar with ha | ha
    · have H : ∀ j : Fin (k+1), ∀ᶠ s in 𝓝[>] (0 : ℝ),
          poisCDF j.val ((j.val : ℝ)+(x-B s)) < p := by
        intro j
        have hc : Continuous (fun s => poisCDF j.val ((j.val : ℝ)+(x-B s))) := by
          unfold poisCDF B g; fun_prop
        exact (hc.continuousAt.eventually
          (Iio_mem_nhds (by
            change poisCDF j.val ((j.val : ℝ)+(x-B 0)) < p
            rw [hB0]
            exact ha j.val (Nat.le_of_lt_succ j.isLt)))).filter_mono
            nhdsWithin_le_nhds
      filter_upwards [Filter.eventually_all.2 H] with s hh
      exact Or.inl fun j hj => hh ⟨j,Nat.lt_succ_of_le hj⟩
    · have hc : Continuous (fun s : ℝ => x-B s) := continuous_const.sub hBc
      have he : 1 < x-B 0 := by rw [hB0]; exact ha
      exact ((hc.continuousAt.eventually (Ioi_mem_nhds he)).filter_mono
        nhdsWithin_le_nhds).mono fun _ h => Or.inr h
  have hposNear : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s := self_mem_nhdsWithin
  obtain ⟨s,hspos,⟨hgs,hBs,hX⟩,hAlt⟩ := (hposNear.and (hsmall.and hsmall')).exists
  have hbB : b < B s := by dsimp [B,g]; linarith only [hb,hspos]
  have hgpos : 0 < g s := add_pos_of_nonneg_of_pos hf.1 hspos
  let D (n : ℕ) := trials 1 (complete ν n) n
  let ρ := trialLaw 1 ν
  let A := approx 1 ν
  let (n : ℕ) := trialLaw_prob zero_le_one hν n
  let (n : ℕ) : IsProbabilityMeasure (A n) := iidSumLaw_isProbability _ _
  have hApr (n : ℕ) : ∀ᵐ y ∂A n, 0 ≤ y :=
    iidSumLaw_nonneg _ ((trialLaw_support 1 hs n).mono fun _ h => h.1)
  have hT (j : ℕ) : Tendsto (fun n => laplace (A n) j) atTop (𝓝 (laplace P j)) := by
    have h := laplace_approx_tendsto zero_le_one hν hs (Nat.cast_nonneg (α := ℝ) j)
    have h' := hP.2.2 (j : ℝ) (Nat.cast_nonneg j)
    change laplace P j = _ at h'
    rw [h']
    exact h
  have hD := tendsto_trials 1 (complete ν)
  have hq₀ := (tendsto_binQuantile_poisQuantile k hp (q := fun _ => p) tendsto_const_nhds).comp hD
  have hq₁ := (tendsto_binQuantile_poisQuantile (k+1) hp (q := fun _ => p) tendsto_const_nhds).comp hD
  have hX' : ∀ᶠ n in atTop, (1-g s)*(if hk' : k < D n then binQuantile hk' p else 0) +
      g s*(if hj : k+1 < D n then binQuantile hj p else 0) < x :=
    ((hq₀.const_mul (1-g s)).add (hq₁.const_mul (g s))).eventually (Iio_mem_nhds hX)
  have hlarge : ∀ᶠ n in atTop, max 7 (k+2) ≤ D n := hD.eventually (eventually_ge_atTop _)
  obtain ⟨N,hN⟩ := exists_nat_ge x
  have hdTall : ∀ᶠ n in atTop, x < (D n : ℝ) :=
    (hD.eventually (eventually_gt_atTop N)).mono fun n hn => hN.trans_lt (Nat.cast_lt.mpr hn)
  have hbig : ∀ᶠ n in atTop, (0 : ℝ) < (D n : ℝ) := hlarge.mono fun n hn =>
    Nat.cast_pos.mpr (by omega)
  have hAlt' : ∀ᶠ n in atTop,
      (∀ j ≤ k, binCDF (D n) j (((j : ℝ)+(x-B s))/(D n : ℝ)) ≤ p) ∨
        (1 ≤ x-B s ∧ g s*(1+1/(D n : ℝ)) > 2*(B s+1)/(D n : ℝ)) := by
    rcases hAlt with hS | hδ
    · have H : ∀ j : Fin (k+1), ∀ᶠ n in atTop,
          binCDF (D n) j.val (((j.val : ℝ)+(x-B s))/(D n : ℝ)) < p := by
        intro j
        exact ((tendsto_binCDF_total j.val ((j.val : ℝ)+(x-B s))).comp hD).eventually
          (Iio_mem_nhds (hS j.val (Nat.le_of_lt_succ j.isLt)))
      filter_upwards [Filter.eventually_all.2 H] with n hn
      exact Or.inl fun j hj => (hn ⟨j,Nat.lt_succ_of_le hj⟩).le
    · have hR : Tendsto (fun n : ℕ => (D n : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp hD
      have hzero : Tendsto (fun n : ℕ => 2*(B s+1)/(D n : ℝ)) atTop (𝓝 0) :=
        hR.const_div_atTop _
      filter_upwards [hzero.eventually (Iio_mem_nhds hgpos),hbig] with n hn hdn
      exact Or.inr ⟨hδ.le,hn.trans_le (by
        have h := mul_nonneg hgpos.le (one_div_nonneg.mpr hdn.le)
        linarith only [h,mul_add (g s) 1 (1/(D n : ℝ))])⟩
  apply lowerTail_le_of_laplace_tendsto hP.2.1 hApr hT hbB (u := fun _ => p) tendsto_const_nhds
  filter_upwards [hlarge,hX',hAlt',hdTall] with n hn hXn hAn hTall
  have hkd : k+1 < D n := by omega
  have hd₇ : 7 ≤ D n := by omega
  have hd : 0 < (D n : ℝ) := Nat.cast_pos.mpr (by omega)
  have he : (D n : ℝ)*(∫ w, w ∂ρ n) = x := by
    rw [trialLaw_moment zero_le_one hν hs,one_div]
    change (D n : ℝ)*((D n : ℝ)⁻¹*x) = x
    rw [← mul_assoc,mul_inv_cancel₀ hd.ne',one_mul]
  change iidLowerTail (D n) (ρ n) (B s) ≤ p
  apply hfinite (D n) k hkd hd₇ (ρ n) (trialLaw_support 1 hs n) hk ⟨hgpos.le,hgs⟩ hp
    he.symm hTall hBs hAn
  rw [dite_eq_left (show k < D n by omega),dite_eq_left hkd] at hXn
  exact hXn.le

end Chord
