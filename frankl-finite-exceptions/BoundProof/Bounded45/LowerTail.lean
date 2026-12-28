module

public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.Continuity
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

/-! The moving closed threshold used in both limits in Proposition 6.1. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Bounded45

/-- A lower tail bound along arbitrarily late indices passes to the limiting law
even when the thresholds vary. No continuity at the limiting threshold is required. -/
theorem lowerTail_of_tendsto {ι : Type*} {l : Filter ι}
    {μ : ι → ProbabilityMeasure ℝ} {ν : ProbabilityMeasure ℝ}
    {b : ι → ℝ} {a : ℝ} {v : ℝ≥0∞}
    (hμ : Tendsto μ l (𝓝 ν)) (hb : Tendsto b l (𝓝 a))
    (hv : ∃ᶠ i in l, v ≤ (μ i : Measure ℝ) (Iic (b i))) :
    v ≤ (ν : Measure ℝ) (Iic a) := by
  let s (n : ℕ) := Iic (a + 1 / (n + 1 : ℝ))
  have hfixed (n : ℕ) : v ≤ (ν : Measure ℝ) (s n) := by
    have hpos : 0 < 1 / (n + 1 : ℝ) := by positivity
    have hlt : a < a + 1 / (n + 1 : ℝ) := lt_add_of_pos_right _ hpos
    have he := hb.eventually_le_const hlt
    have hfreq : ∃ᶠ i in l, v ≤ (μ i : Measure ℝ) (s n) :=
      (hv.and_eventually he).mono fun i hi => hi.1.trans (measure_mono (Iic_subset_Iic.mpr hi.2))
    exact (le_limsup_of_frequently_le hfreq).trans
      (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hμ isClosed_Iic)
  have hanti : Antitone s := by
    intro n m hnm
    apply Iic_subset_Iic.mpr
    apply add_le_add_right
    exact one_div_le_one_div_of_le (by positivity) (by gcongr)
  have hinter : (⋂ n, s n) = Iic a := by
    ext x
    simp only [mem_iInter, mem_Iic, s]
    constructor
    · intro hx
      by_contra! h
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr h)
      exact (not_lt_of_ge (hx n)) (by linarith)
    · intro hx n
      exact hx.trans (le_add_of_nonneg_right (by positivity))
  rw [← hinter, hanti.measure_iInter (fun _ => measurableSet_Iic.nullMeasurableSet)
    ⟨0, measure_ne_top _ _⟩]
  exact le_iInf hfixed

/-- The same closed-threshold argument when the available lower bounds vary. -/
theorem lowerTail_of_tendsto_bounds {ι : Type*} {l : Filter ι} [NeBot l]
    {μ : ι → ProbabilityMeasure ℝ} {ν : ProbabilityMeasure ℝ}
    {b : ι → ℝ} {a : ℝ} {v : ι → ℝ≥0∞} {V : ℝ≥0∞}
    (hμ : Tendsto μ l (𝓝 ν)) (hb : Tendsto b l (𝓝 a)) (hV : Tendsto v l (𝓝 V))
    (hv : ∀ᶠ i in l, v i ≤ (μ i : Measure ℝ) (Iic (b i))) :
    V ≤ (ν : Measure ℝ) (Iic a) := by
  by_contra! h
  obtain ⟨q, hq, hq'⟩ := exists_between h
  have hev : ∀ᶠ i in l, q ≤ (μ i : Measure ℝ) (Iic (b i)) := by
    filter_upwards [hV.eventually_const_le hq', hv] with i hqv hvi
    exact hqv.trans hvi
  have hfreq := hev.frequently
  exact hq.not_ge (lowerTail_of_tendsto hμ hb hfreq)

end Bounded45
