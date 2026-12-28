module

public import Chord.BinomialStrict
public import Chord.PoissonApproximation
public import Chord.FiniteQuota
public import Mathlib.Probability.Distributions.Binomial

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory unitInterval

namespace Chord

private theorem laplace_bernoulli (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    {m : ℝ} (hs : ∀ᵐ z ∂ρ, z ∈ ({0, 1} : Set ℝ)) (hm : (∫ z, z ∂ρ) = m) (t : ℝ) :
    laplace ρ t = Real.exp (-t) * m + (1 - m) := by
  have hI : Integrable (fun z : ℝ => z) ρ := by
    have h01 : ∀ᵐ z ∂ρ, z ∈ Set.Icc (0 : ℝ) 1 := by
      filter_upwards [hs] with z hz
      rcases hz with h | h <;> simp_all
    exact (integrable_const (1 : ℝ)).mono_nonneg measurable_id.aestronglyMeasurable
      (h01.mono fun _ h => h.1) (h01.mono fun _ h => h.2)
  have heq : (fun z : ℝ => Real.exp (-t*z)) =ᵐ[ρ] (fun z => (Real.exp (-t) - 1) * z + 1) := by
    filter_upwards [hs] with z hz
    rcases hz with h | h
    · change z = 0 at h
      simp [h]
    · change z = 1 at h
      simp [h]
  rw [laplace, integral_congr_ae heq,
    integral_add (hI.const_mul _) (integrable_const _),
    integral_const_mul, hm, integral_const, probReal_univ, smul_eq_mul, one_mul]
  ring

private theorem laplace_binomial (d : ℕ) (p : I) (t : ℝ) :
    laplace Bin(ℝ,d,p) t = (Real.exp (-t) * p + (1 - p))^d := by
  rw [laplace, integral_map_cast_binomial, add_pow, Nat.range_succ_eq_Iic]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_pow, ← Real.exp_nat_mul]
  simp only [smul_eq_mul]
  rw [show -t * (i : ℝ) = (i : ℝ) * -t by ring]
  ring

theorem iidSumLaw_eq_binomial (d : ℕ) (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (p : I) (hs : ∀ᵐ z ∂ρ, z ∈ ({0, 1} : Set ℝ)) (hm : (∫ z, z ∂ρ) = p) :
    iidSumLaw d ρ = Bin(ℝ,d,p) := by
  have hρ : ∀ᵐ z ∂ρ, 0 ≤ z := by
    filter_upwards [hs] with z hz
    rcases hz with h | h <;> simp_all
  have hBin : ∀ᵐ z ∂Bin(ℝ,d,p), 0 ≤ z :=
    (ae_map_iff (p := fun z : ℝ => 0 ≤ z) (Measurable.of_discrete.aemeasurable)
      (measurableSet_le measurable_const measurable_id)).mpr (ae_of_all _ fun n => Nat.cast_nonneg n)
  exact ext_of_laplace_eq (iidSumLaw_nonneg d hρ) hBin
    (fun k => by rw [iidSumLaw_laplace, laplace_bernoulli ρ hs hm, laplace_binomial])

theorem lowerTail_binomial {d k : ℕ} (hk : k ≤ d) (p : I)
    {b : ℝ} (hb : (k : ℝ) ≤ b) (hb' : b < (k : ℝ) + 1) :
    Bin(ℝ,d,p).real (Set.Iic b) = binCDF d k p := by
  rw [← integral_indicator_one measurableSet_Iic, integral_map_cast_binomial, binCDF]
  have hsub : Finset.range (k+1) ⊆ Finset.Iic d := by
    intro j hj
    simp only [Finset.mem_range] at hj
    exact Finset.mem_Iic.mpr (by omega)
  rw [← Finset.sum_subset hsub]
  · apply Finset.sum_congr rfl
    intro j hj
    have hj' : (j : ℝ) ∈ Set.Iic b := by
      exact (Nat.cast_le.mpr (by simpa using hj)).trans hb
    simp [Set.indicator_of_mem hj', smul_eq_mul]
  · intro j _ hj
    have hlt : k < j := by simp only [Finset.mem_range, not_lt] at hj; omega
    have hj' : (j : ℝ) ∉ Set.Iic b := not_le.mpr (lt_of_lt_of_le hb' (by exact_mod_cast hlt))
    simp [Set.indicator_of_notMem hj']

theorem iidSumLaw_bernoulli_bound {d : ℕ} {c l : ℝ} (hc : 1 ≤ c) (hl : 0 < l)
    (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (p : I) (hs : ∀ᵐ z ∂ρ, z ∈ ({0, 1} : Set ℝ))
    (hm : (∫ z, z ∂ρ) = p)
    (hb : 0 ≤ d * (p : ℝ) / c - l) (hb' : d * (p : ℝ) / c - l < d) :
    let b := d * (p : ℝ) / c - l
    let P := (iidSumLaw d ρ).real (Set.Iic b)
    P ≤ V d c l ∧ (P = V d c l → ∃ k : ℕ, b = k ∧ c * (k + l) ≤ d ∧
      candidate d c l k = V d c l) := by
  let b := d * (p : ℝ) / c - l
  let k := ⌊b⌋₊
  have hk := Nat.floor_le hb
  have hk' := Nat.lt_floor_add_one b
  have hkd : k < d := Nat.cast_lt.mp (hk.trans_lt hb')
  have hc₀ : 0 < c := by linarith
  have hd₀ : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  let q := c * (k + l) / (d : ℝ)
  have hq : q ≤ (p : ℝ) := by
    have h := (le_div_iff₀ hc₀).mp (show (k : ℝ) + l ≤ d * (p : ℝ) / c from by
      linarith)
    apply (div_le_iff₀ hd₀).mpr
    simpa [mul_comm] using h
  have hq₀ : 0 ≤ q := by dsimp [q]; positivity
  have hq₁ : q ≤ 1 := hq.trans p.property.2
  have hfeas : c * (k + l) ≤ d := (div_le_one hd₀).mp hq₁
  have hV : candidate d c l k ≤ V d c l :=
    le_csSup (feasible_bounded hc hl) (Set.mem_insert_of_mem _ ⟨k, hfeas, rfl⟩)
  have hp : (iidSumLaw d ρ).real (Set.Iic b) = binCDF d k p := by
    rw [iidSumLaw_eq_binomial d ρ p hs hm, lowerTail_binomial hkd.le p hk hk']
  have hC : binCDF d k p ≤ candidate d c l k :=
    (binCDF_strictAntiOn hkd).antitoneOn ⟨hq₀, hq₁⟩ p.property hq
  refine ⟨hp.trans_le (hC.trans hV), fun he => ⟨k, ?_, hfeas, le_antisymm hV ?_⟩⟩
  · have hqe : q = p := by
      refine eq_of_le_of_not_lt hq (fun hlt => ?_)
      have h := (binCDF_strictAntiOn hkd) ⟨hq₀, hq₁⟩ p.property hlt
      exact (not_lt_of_ge hV) ((hp.symm.trans he) ▸ h)
    have hh := (div_eq_iff hd₀.ne').mp hqe
    refine sub_eq_iff_eq_add.mpr ((div_eq_iff hc₀.ne').mpr ?_)
    linarith only [hh]
  · rw [← he, hp]
    exact hC

theorem iid_bound_of_bernoulli {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {d : ℕ} (hd : 1 ≤ d)
    {c l μ : ℝ} (hc : 1 ≤ c) (hl : 0 < l) (Y : Fin d → Ω → ℝ)
    (hmeas : ∀ i, Measurable (Y i)) (hind : iIndepFun Y P)
    (hlaw : ∀ i j, P.map (Y i) = P.map (Y j))
    (hrange : ∀ i, ∀ᵐ ω ∂P, Y i ω ∈ ({0,1} : Set ℝ))
    (hmean : ∀ i, ∫ ω, Y i ω ∂P = μ) :
    let b := (d : ℝ) * μ / c - l
    let p := P.real {ω | ∑ i, Y i ω ≤ b}
    p ≤ V d c l ∧ (0 < V d c l → p = V d c l →
      (∀ i, ∀ᵐ ω ∂P, Y i ω ∈ ({0,1} : Set ℝ)) ∧
      ∃ k : ℕ, b = k ∧ c * (k + l) ≤ d ∧ candidate d c l k = V d c l) := by
  let b := (d : ℝ) * μ / c - l
  let p := P.real {ω | ∑ i, Y i ω ≤ b}
  change p ≤ V d c l ∧ _
  by_cases hb : 0 ≤ b
  · let j : Fin d := ⟨0, by omega⟩
    let ρ := P.map (Y j)
    have hρ : IsProbabilityMeasure ρ := ⟨by
      change P.map (Y j) Set.univ = 1
      rw [Measure.map_apply (hmeas j) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    have hs : ∀ᵐ z ∂ρ, z ∈ ({0,1} : Set ℝ) :=
      (ae_map_iff (p := fun z : ℝ => z ∈ ({0,1} : Set ℝ)) (hmeas j).aemeasurable
        ((measurableSet_singleton (1 : ℝ)).insert 0)).mpr (hrange j)
    have hμ : (∫ z, z ∂ρ) = μ := by
      change (∫ x, id x ∂(P.map (Y j))) = μ
      rw [integral_map (hmeas j).aemeasurable aestronglyMeasurable_id]
      exact hmean j
    have hu : ∀ᵐ z ∂ρ, z ∈ Set.Icc (0 : ℝ) 1 := hs.mono fun z hz => by
      rcases hz with hz | hz <;> simp_all
    have hμI : μ ∈ Set.Icc (0 : ℝ) 1 := by
      rw [← hμ]
      have hI : Integrable (fun z : ℝ => z) ρ :=
        (integrable_const (1 : ℝ)).mono_nonneg measurable_id.aestronglyMeasurable
          (hu.mono fun _ h => h.1) (hu.mono fun _ h => h.2)
      refine ⟨integral_nonneg_of_ae (hu.mono fun _ h => h.1), ?_⟩
      simpa [probReal_univ] using integral_mono_ae hI (integrable_const (1 : ℝ)) (hu.mono fun _ h => h.2)
    have hb' : b < d := by
      have hh : (d : ℝ) * μ ≤ d := by
        simpa using (mul_le_mul_of_nonneg_left hμI.2 (Nat.cast_nonneg d))
      have hdc : (d : ℝ) ≤ d * c := by
        simpa using (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg d))
      have hquot := (div_le_iff₀ (show 0 < c by linarith)).mpr (hh.trans hdc)
      dsimp [b]
      linarith
    have hsm : Measurable (fun ω : Ω => ∑ i, Y i ω) := Finset.measurable_sum _ (fun i _ => hmeas i)
    have hVec : Measurable (fun ω : Ω => (Y · ω)) := measurable_pi_iff.mpr hmeas
    have hmap : P.map (fun ω : Ω => ∑ i, Y i ω) = iidSumLaw d ρ := by
      change P.map ((fun ω : Fin d → ℝ => ∑ i, ω i) ∘ (fun ω : Ω => (Y · ω))) =
        iidSumLaw d ρ
      rw [iidSumLaw, ← Measure.map_map (measurable_iidSum d) hVec,
        hind.map_fun_eq_pi_map (fun i => (hmeas i).aemeasurable)]
      rw [show (fun i : Fin d => P.map (Y i)) = (fun _ : Fin d => ρ) from
        funext (fun i => hlaw i j)]
    have hp : p = (iidSumLaw d ρ).real (Set.Iic b) := by
      rw [← hmap, map_measureReal_apply hsm measurableSet_Iic]
      rfl
    let pμ : I := ⟨μ, hμI⟩
    obtain ⟨h₁, h₂⟩ := iidSumLaw_bernoulli_bound (d := d) hc hl ρ pμ hs hμ hb hb'
    refine ⟨hp.trans_le h₁, fun _ he => ⟨hrange, h₂ (hp.symm.trans he)⟩⟩
  · obtain ⟨hp₀, hV⟩ := iid_bound_negative_quota P hc hl Y
      (fun i => (hrange i).mono fun z hz => by rcases hz with hz | hz <;> simp_all) (lt_of_not_ge hb)
    exact ⟨hp₀.le.trans hV, fun hpos he => False.elim (by linarith only [he, hp₀, hpos])⟩

end Chord
