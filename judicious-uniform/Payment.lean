module

public import Average

@[expose] public section

open Finset MeasureTheory
noncomputable section
namespace TwoColours.Clock
open Greedy
variable {V : Type} [DecidableEq V] [Fintype V] {r : ℕ} (C : Clock r)

/-- After forcing F, the two endpoints l and p are fixed. For each
resampling t with positive charge, b is the original threshold and
k the link share there. The measure already includes the early density. -/
theorem pay_interval (F : Finset V) {ν : Measure ℝ} [IsFiniteMeasure ν]
    {l p : ℝ} (hl : 0 ≤ l) (hp : p ≤ 1)
    (hs : ∀ᵐ v ∂ν, v ∈ Set.Icc l p)
    {q : (V → ℝ) → ℝ} (hq : Integrable q (iid C.distribution.measure))
    {g : ℝ → ℝ} (hg : Integrable g ν) (hn : ∀ v ∈ Set.Icc l p, 0 ≤ g v)
    (bound : ∀ t, 0 < q t → ∃ b k : ℝ,
      q t ≤ ν.real (Set.Icc b p) * k ∧
      ∀ v ∈ Set.Icc b p, t ∈ byTime F v ∧ k ≤ g v) :
    (∫ t, q t ∂iid C.distribution.measure) ≤ ∫ v, C.h v ^ F.card * g v ∂ν := by
  have hu : ∀ᵐ v ∂ν, v ∈ Set.Icc (0:ℝ) 1 := hs.mono fun _ hv =>
    ⟨hl.trans hv.1,hv.2.trans hp⟩
  rw [← C.average F hu hg]
  refine integral_mono hq (C.tests_integrable F hg).integral_prod_left ?_
  intro t
  have hi : Integrable (fun v => (byTime F v).indicator (fun _ => g v) t) ν := by
    let A := {v | t ∈ byTime F v}
    have hm : MeasurableSet A := by
      change MeasurableSet {v : ℝ | ∀ i ∈ F, t i ≤ v}
      simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
        measurableSet_le (measurable_const (a := t i)) measurable_id
    convert hg.indicator hm using 1
    funext v
    simp [Set.indicator,A]
  have nn (v : ℝ) (hv : v ∈ Set.Icc l p) :
      0 ≤ (byTime F v).indicator (fun _ => g v) t :=
    Set.indicator_nonneg (fun _ _ => hn v hv) _
  by_cases h : 0 < q t
  · obtain ⟨b,k,hb,hk⟩ := bound t h
    refine hb.trans ?_
    rw [← smul_eq_mul,← integral_indicator_const _ measurableSet_Icc]
    refine integral_mono_ae ((integrable_const k).indicator measurableSet_Icc) hi ?_
    filter_upwards [hs] with v hv
    by_cases he : v ∈ Set.Icc b p
    · rw [Set.indicator_of_mem he,Set.indicator_of_mem (hk v he).1]
      exact (hk v he).2
    · rw [Set.indicator_of_notMem he]
      exact nn v hv
  · exact (le_of_not_gt h).trans (integral_nonneg_of_ae (hs.mono nn))

def earlyRate (a : ℕ) (l p : ℝ) (ν : Measure ℝ) :=
  ∫ v, (2:ℝ)^r * C.h v ^ (r-1-a) / (C.β l - C.β p) ∂ν

theorem pay_trace (S U : Finset V) {w : Finset V → ℝ}
    (hw : 0 ≤ w S) (ht : S.card < r)
    {ν : Measure ℝ} [IsFiniteMeasure ν] {l p : ℝ}
    (hl : l ∈ Set.Ioo (0:ℝ) 1) (hp : p ∈ Set.Ioo (0:ℝ) 1) (hle : l ≤ p)
    (hs : ∀ᵐ v ∂ν, v ∈ Set.Icc l p)
    {q : (V → ℝ) → ℝ} (hq : Integrable q (iid C.distribution.measure))
    (bound : ∀ t, 0 < q t → ∃ b k : ℝ,
      q t ≤ ν.real (Set.Icc b p) * k ∧
      ∀ v ∈ Set.Icc b p, t ∈ byTime (S \ U) v ∧
        k ≤ C.coeff w S v / (C.β l - C.β p)) :
    (∫ t, q t ∂iid C.distribution.measure) ≤
      w S * C.earlyRate (S ∩ U).card l p ν := by
  let g := fun v => C.coeff w S v / (C.β l - C.β p)
  have sub : Set.Icc l p ⊆ Set.Icc (0:ℝ) 1 := Set.Icc_subset_Icc hl.1.le hp.2.le
  have hc : ContinuousOn g (Set.Icc l p) :=
    (continuousOn_const.mul ((C.hc.mono sub).pow _)).div_const _
  have hi : Integrable g ν := by
    have ha : IntegrableOn g (Set.Icc l p) ν := hc.integrableOn_compact isCompact_Icc
    rwa [IntegrableOn,Measure.restrict_eq_self_of_ae_mem hs] at ha
  have nn (v) (hv : v ∈ Set.Icc l p) : 0 ≤ g v := by
    have hd := sub_nonneg.mpr (C.decreasing.antitoneOn hl hp hle)
    have hh := C.hpos (sub hv)
    unfold g coeff
    positivity
  refine (C.pay_interval _ hl.1.le hp.2.le hs hq hi nn bound).trans_eq ?_
  unfold earlyRate
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with v
  have he : r-1-(S ∩ U).card = (S \ U).card + (r-1-S.card) := by
    have := card_sdiff_add_card_inter S U
    omega
  unfold g coeff
  rw [he,pow_add]
  ring

end TwoColours.Clock
