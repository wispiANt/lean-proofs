module

public import Chord.PoissonApproximation
public import Chord.PoissonUnit

@[expose] public section

/-! Transfer at c = 1 by rescaling the intensity parameter while holding
the Poisson law and closed quota fixed. Only finitely many benchmark
indices can increase under this rescaling. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Chord.PoissonApproximation

open IntensityApproximation

theorem lower_tail_of_finite_bound_at_one (hfinite : FiniteTailBound) {l : ℝ}
    (hl : 0 < l) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure ℝ) (hs : ∀ᵐ w ∂ν, w ∈ Ioc (0 : ℝ) 1)
    (hν : Integrable (fun w : ℝ => w) ν)
    (S : Ω → ℝ) (hlaw : PoissonSum P 1 ν S) :
    P.real {ω | S ω ≤ (∫ w, w ∂ν)-l} ≤ Vinf 1 l := by
  let b := moment ν-l
  let c (n : ℕ) := 1+cutoff n
  let l' (n : ℕ) := moment ν/c n-b
  have hc (n : ℕ) : 1 < c n := lt_add_of_pos_right _ (by unfold cutoff; positivity)
  have hcpos (n : ℕ) : 0 < c n := zero_lt_one.trans (hc n)
  have hcT : Tendsto c atTop (𝓝 1) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_cutoff
  have hlT : Tendsto l' atTop (𝓝 l) := by
    have h := (tendsto_const_nhds (x := moment ν)).div hcT one_ne_zero
    have h := h.sub (tendsto_const_nhds (x := b))
    have he : moment ν/1-b = l := by dsimp [b]; ring
    rw [he] at h
    exact h
  have hbound := poisson_benchmark_bddAbove zero_lt_one hl
  have hCDF (k : ℕ) : Continuous (poisCDF k) := by unfold poisCDF; fun_prop
  obtain ⟨N,hN⟩ := exists_nat_ge b
  apply le_of_forall_gt_imp_ge_of_dense
  intro A hA
  have hsmall : ∀ᶠ n in atTop, ∀ k ∈ Finset.range N,
      poisCDF k (c n*((k : ℝ)+l' n)) < A := by
    rw [Finset.eventually_all]
    intro k _
    have he : Tendsto (fun n => c n*((k : ℝ)+l' n)) atTop (𝓝 (1*((k : ℝ)+l))) :=
      hcT.mul ((tendsto_const_nhds (x := (k : ℝ))).add hlT)
    exact ((hCDF k).continuousAt.tendsto.comp he).eventually
      (Iio_mem_nhds ((le_ciSup hbound k).trans_lt hA))
  obtain ⟨n,hn,hnl⟩ := (hsmall.and (hlT.eventually (Ioi_mem_nhds hl))).exists
  have hlarge (k : ℕ) (hk : N ≤ k) :
      poisCDF k (c n*((k : ℝ)+l' n)) ≤ Vinf 1 l := by
    have hkb : b ≤ (k : ℝ) := hN.trans (Nat.cast_le.mpr hk)
    have he : c n*((k : ℝ)+l' n) = (k : ℝ)+l+(c n-1)*((k : ℝ)-b) := by
      dsimp only [l']
      rw [mul_add, mul_sub (c n) (moment ν/c n) b, mul_div_cancel₀ _ (hcpos n).ne']
      dsimp [b]
      ring
    have hle : (k : ℝ)+l ≤ c n*((k : ℝ)+l' n) := by
      rw [he]
      exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (hc n).le) (sub_nonneg.mpr hkb))
    exact ((poisCDF_strictAntiOn k).antitoneOn
      (show (k : ℝ)+l ∈ Ici 0 from add_nonneg (Nat.cast_nonneg _) hl.le)
      (show c n*((k : ℝ)+l' n) ∈ Ici 0 from mul_nonneg (hcpos n).le (by positivity)) hle).trans
        (by
          have hk' : poisCDF k (1 * ((k : ℝ)+l)) ≤ Vinf 1 l := le_ciSup hbound k
          simpa only [one_mul] using hk')
  have hV : Vinf (c n) (l' n) ≤ A := by
    apply ciSup_le
    intro k
    by_cases hk : k < N
    · exact (hn k (Finset.mem_range.mpr hk)).le
    · exact (hlarge k (le_of_not_gt hk)).trans hA.le
  let ν' := ENNReal.ofReal (c n)⁻¹ • ν
  have hν' : Integrable (fun w : ℝ => w) ν' := hν.smul_measure ENNReal.ofReal_ne_top
  have hs' : ∀ᵐ w ∂ν', w ∈ Ioc (0 : ℝ) 1 := Measure.ae_smul_measure hs _
  have hinv := inv_nonneg.mpr (hcpos n).le
  have hmean : ∫ w, w ∂ν' = moment ν/c n := by
    rw [integral_smul_measure, ENNReal.toReal_ofReal hinv, smul_eq_mul]
    change (c n)⁻¹*moment ν = moment ν/c n
    rw [div_eq_mul_inv,mul_comm]
  have hP' : PoissonSum P (c n) ν' S := by
    refine ⟨hlaw.1,hlaw.2.1,fun t ht => ?_⟩
    rw [hlaw.2.2 t ht,integral_smul_measure,ENNReal.toReal_ofReal hinv,smul_eq_mul,← mul_assoc,
      mul_inv_cancel₀ (hcpos n).ne']
  have h := lower_tail_of_finite_bound hfinite (hc n) hnl P ν' hs' hν' S hP'
  rw [hmean,show moment ν/c n-l' n = b by dsimp [l']; ring] at h
  exact h.trans hV

theorem lower_tail_of_finite_bound_all (hfinite : FiniteTailBound) {c l : ℝ}
    (hc : 1 ≤ c) (hl : 0 < l) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ν : Measure ℝ) (hs : ∀ᵐ w ∂ν, w ∈ Ioc (0 : ℝ) 1)
    (hν : Integrable (fun w : ℝ => w) ν) (S : Ω → ℝ) (hlaw : PoissonSum P c ν S) :
    P.real {ω | S ω ≤ (∫ w, w ∂ν)-l} ≤ Vinf c l := by
  rcases hc.eq_or_lt with rfl | hc
  · exact lower_tail_of_finite_bound_at_one hfinite hl P ν hs hν S hlaw
  · exact lower_tail_of_finite_bound hfinite hc hl P ν hs hν S hlaw

end Chord.PoissonApproximation
