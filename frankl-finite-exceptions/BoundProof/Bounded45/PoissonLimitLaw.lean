module

public import BoundProof.Bounded45.JumpMeasure
public import BoundProof.Bounded45.PoissonRigidity
public import Chord.PoissonUnit

@[expose] public section

/-! Identify the limiting jump law from its Laplace transforms and apply (I_P). -/

namespace Bounded45

open Filter MeasureTheory
open scoped Topology ENNReal

private theorem laplace_lowerTail_ge {ι : Type*} {l : Filter ι} [l.NeBot]
    {P : Measure ℝ} [IsProbabilityMeasure P] {Ps : ι → Measure ℝ}
    [∀ i, IsProbabilityMeasure (Ps i)]
    (hP : ∀ᵐ x ∂P, 0 ≤ x) (hPs : ∀ i, ∀ᵐ x ∂Ps i, 0 ≤ x)
    (hLaplace : ∀ k : ℕ, Tendsto (fun i => Chord.laplace (Ps i) k) l
      (𝓝 (Chord.laplace P k)))
    {a v : ℝ} {as vs : ι → ℝ} (ha : Tendsto as l (𝓝 a)) (hv : Tendsto vs l (𝓝 v))
    (hineq : ∀ᶠ i in l, vs i ≤ (Ps i).real (Set.Iic (as i))) :
    v ≤ P.real (Set.Iic a) := by
  by_contra! h
  let b := (P.real (Set.Iic a) + v) / 2
  have hleft : P.real (Set.Iic a) < b := by dsimp [b]; linarith
  have hright : b < v := by dsimp [b]; linarith
  have hcdf : ProbabilityTheory.cdf P a < b := by rwa [ProbabilityTheory.cdf_eq_real]
  have hrightcdf := ((ProbabilityTheory.cdf P).right_continuous a).mono Set.Ioi_subset_Ici_self
  have hBEvent : ∀ᶠ B in 𝓝[>] a, a < B := self_mem_nhdsWithin
  obtain ⟨B, hB, hV⟩ := (hBEvent.and
    (hrightcdf.eventually (Iio_mem_nhds hcdf))).exists
  rw [ProbabilityTheory.cdf_eq_real] at hV
  have hPsB := Chord.eventually_lowerTail_lt_of_laplace_tendsto hP hPs hLaplace hV
  have hbad : ∀ᶠ i in l, False := by
    filter_upwards [hineq, hPsB, ha.eventually_le_const (show a < B from hB),
      hv.eventually_const_le hright] with i hi hBi hai hvi
    exact hBi.not_ge (hvi.trans (hi.trans (measureReal_mono (Set.Iic_subset_Iic.mpr hai))))
  exact hbad.exists.elim fun _ h => h

/-- The limiting weighted measure yields a translated Poisson law. Exact
equality at the benchmark removes the translation and determines the rank. -/
theorem poissonWeightedLimit {ι : Type*} {l : Filter ι} [l.NeBot]
    (Q : Measure ℝ) [IsFiniteMeasure Q] (hQ : ∀ᵐ w ∂Q, w ∈ Set.Icc (0 : ℝ) 1)
    (hIP : InequalityIP.{0}) {c L : ℝ} (hc : 1 < c) (hL : 0 < L)
    (hV : 0 < Chord.Vinf c L)
    {Ps : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (Ps i)]
    (hPs : ∀ i, ∀ᵐ x ∂Ps i, 0 ≤ x)
    (hLaplace : ∀ k : ℕ, Tendsto (fun i => Chord.laplace (Ps i) k) l
      (𝓝 (Real.exp (-(c * ∫ w, laplaceKernel k w ∂Q)))))
    {as vs : ι → ℝ} (ha : Tendsto as l (𝓝 (Q.real Set.univ - L)))
    (hv : Tendsto vs l (𝓝 (Chord.Vinf c L)))
    (hineq : ∀ᶠ i in l, vs i ≤ (Ps i).real (Set.Iic (as i))) :
    (∀ᵐ w ∂Q, w = 1) ∧ ∃ K : ℕ, Q.real Set.univ = K + L ∧
      Chord.poisCDF K (c * (K + L)) = Chord.Vinf c L := by
  let ν := jumpMeasure Q
  let q := Q.real {0}
  let x := ∫ w, w ∂ν
  have hmass : Q.real Set.univ = q + x := weightedMeasure_mass_split hQ
  have hc₀ : 0 < c := by linarith
  have hν := jumpMeasure_weight_integrable Q
  have hsν := jumpMeasure_support Q
  obtain ⟨P, hprob, hP⟩ := Chord.exists_PoissonSum_law hc₀.le hν hsν
  let S (z : ℝ) := z + c * q
  have hS : Measurable S := by dsimp [S]; fun_prop
  let P' := P.map S
  have hprob' : IsProbabilityMeasure P' :=
    (Measure.isProbabilityMeasure_map_iff hS.aemeasurable).mpr hprob
  have hP' : ∀ᵐ y ∂P', 0 ≤ y := by
    apply (ae_map_iff hS.aemeasurable (measurableSet_le measurable_const measurable_id)).2
    filter_upwards [hP.2.1] with y hy
    exact add_nonneg hy (mul_nonneg hc₀.le measureReal_nonneg)
  have hLap (k : ℕ) : Chord.laplace P' k = Real.exp (-(c * ∫ w, laplaceKernel k w ∂Q)) := by
    rw [Chord.laplace, integral_map hS.aemeasurable (by fun_prop)]
    have he (z : ℝ) : Real.exp (-(k : ℝ) * S z) =
        Real.exp (-(k : ℝ) * (c * q)) * Real.exp (-(k : ℝ) * z) := by
      rw [← Real.exp_add]
      congr 1
      dsimp [S]
      ring
    simp_rw [he]
    have hPint := hP.2.2 (k : ℝ) (Nat.cast_nonneg k)
    simp only [id_eq] at hPint
    rw [integral_const_mul, hPint, ← Real.exp_add,
      kernel_split hQ (Nat.cast_nonneg k)]
    congr 1
    dsimp [ν, q]
    ring
  have hlower := laplace_lowerTail_ge hP' hPs (fun k => (hLap k).symm ▸ hLaplace k) ha hv hineq
  have hmassTail : P'.real (Set.Iic (Q.real Set.univ - L)) =
      P.real {z | z ≤ x - (L + (c - 1) * q)} := by
    rw [Measure.real, Measure.map_apply hS measurableSet_Iic]
    congr 2
    ext z
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq, S, hmass]
    constructor <;> intro h <;> linarith
  rw [hmassTail] at hlower
  have hb : 0 ≤ x - (L + (c - 1) * q) := by
    by_contra! hn
    have hn' : ∀ᵐ z ∂P, z ∉ {z | z ≤ x - (L + (c - 1) * q)} :=
      hP.2.1.mono fun z hz => by simpa only [Set.mem_ofPred_eq, not_le, id_eq] using hn.trans_le hz
    have hempty := measure_eq_zero_iff_ae_notMem.mpr hn'
    rw [Measure.real, hempty, ENNReal.toReal_zero] at hlower
    linarith
  obtain ⟨hq, hunit⟩ := poissonLimit_noDrift P hIP (lam := L) (q := q) hc hL measureReal_nonneg ν hsν hν id hP hb hlower
  have hb' : 0 ≤ x - L := by simpa only [hq, mul_zero, add_zero] using hb
  have htail : Chord.Vinf c L ≤ P.real {z | z ≤ x - L} := by
    simpa only [hq, mul_zero, add_zero] using hlower
  have hbound := Chord.poisson_bound_of_unit (P := P) hc hL ν hunit id hP hb'
  obtain ⟨K, hK, hOpt⟩ := hbound.2.mp (hbound.1.antisymm htail)
  refine ⟨?_, K, ?_, hOpt⟩
  · exact jumpMeasure_unit_to_weighted hQ hq hunit
  · change x - L = (K : ℝ) at hK
    linarith

end Bounded45
