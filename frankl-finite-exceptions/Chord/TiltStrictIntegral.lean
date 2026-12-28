module

public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! A strict pointwise comparison on the positive half-line contributes
a fixed positive integral gap before the upper endpoint tends to infinity. -/

open MeasureTheory Filter Set
open scoped Topology

namespace Chord

theorem strict_interval_gap {F G : ℝ → ℝ} (hF : Continuous F) (hG : Continuous G)
    (hlt : ∀ t > 0, F t < G t) :
    ∃ gap > (0 : ℝ), ∀ b ≥ (1 : ℝ), (∫ t in 0..b, F t)+gap ≤ ∫ t in 0..b, G t := by
  let H := G-F
  have hH : Continuous H := hG.sub hF
  have hHpos (t : ℝ) (ht : 0 < t) : 0 < H t := sub_pos.mpr (hlt t ht)
  let gap := ∫ t in 0..1, H t
  have hgap : 0 < gap := by
    unfold gap
    rw [intervalIntegral.integral_of_le zero_le_one]
    let P := volume.restrict (Ioc (0 : ℝ) 1)
    have hp : 0 < P (Function.support H) := by
      have hsub : Ioc (0 : ℝ) 1 ⊆ Function.support H := fun _ ht =>
        Function.mem_support.mpr (hHpos _ ht.1).ne'
      refine lt_of_lt_of_le ?_ (measure_mono hsub)
      simp [P]
    have hnonneg : 0 ≤ᵐ[P] H :=
      (ae_restrict_mem (μ := volume) (s := Ioc (0 : ℝ) 1) measurableSet_Ioc).mono
        fun t ht => (hHpos t ht.1).le
    apply (integral_pos_iff_support_of_nonneg_ae hnonneg ?_).mpr hp
    exact ((hH.intervalIntegrable (μ := volume) 0 1).1)
  refine ⟨gap, hgap, fun b hb => ?_⟩
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hH.intervalIntegrable (μ := volume) 0 1) (hH.intervalIntegrable (μ := volume) 1 b)
  have htail : 0 ≤ ∫ t in 1..b, H t :=
    intervalIntegral.integral_nonneg hb (fun t ht => (hHpos t (zero_lt_one.trans_le ht.1)).le)
  have hs : (∫ t in 0..b, G t) - (∫ t in 0..b, F t) = ∫ t in 0..b, H t :=
    (intervalIntegral.integral_sub (hG.intervalIntegrable 0 b) (hF.intervalIntegrable 0 b)).symm
  change gap + (∫ t in 1..b, H t) = ∫ t in 0..b, H t at hsplit
  linarith only [hsplit, htail, hs]

theorem halfline_lt_of_finite_upper {F G H : ℝ → ℝ} {A : ℝ}
    (hF : Continuous F) (hH : Continuous H)
    (hFH : ∀ t > 0, F t < H t)
    (hHG : ∀ b > 0, (∫ t in 0..b, H t) ≤ ∫ t in 0..b, G t)
    (hlimit : Tendsto (fun b => ∫ t in 0..b, F t) atTop (𝓝 A))
    (hG : IntegrableOn G (Ioi 0)) :
    A < ∫ t in Ioi 0, G t := by
  obtain ⟨gap, hpos, hg⟩ := strict_interval_gap hF hH hFH
  have hup := intervalIntegral_tendsto_integral_Ioi 0 hG tendsto_id
  have hl : A+gap ≤ ∫ t in Ioi 0, G t := by
    apply le_of_tendsto_of_tendsto (hlimit.add_const gap) hup
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with b hb
    exact (hg b hb).trans (hHG b (zero_lt_one.trans_le hb))
  linarith only [hl, hpos]

theorem halfline_lt_of_finite_lower {F G H : ℝ → ℝ} {A : ℝ}
    (hG : Continuous G) (hH : Continuous H)
    (hHG : ∀ t > 0, H t < G t)
    (hFH : ∀ b > 0, (∫ t in 0..b, F t) ≤ ∫ t in 0..b, H t)
    (hlimit : Tendsto (fun b => ∫ t in 0..b, G t) atTop (𝓝 A))
    (hF : IntegrableOn F (Ioi 0)) :
    (∫ t in Ioi 0, F t) < A := by
  obtain ⟨gap, hpos, hg⟩ := strict_interval_gap hH hG hHG
  have hlo := (intervalIntegral_tendsto_integral_Ioi 0 hF tendsto_id).add_const gap
  have hl : (∫ t in Ioi 0, F t)+gap ≤ A := by
    apply le_of_tendsto_of_tendsto hlo hlimit
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with b hb
    exact (add_le_add_left (hFH b (zero_lt_one.trans_le hb)) gap).trans (hg b hb)
  linarith only [hl, hpos]

end Chord
