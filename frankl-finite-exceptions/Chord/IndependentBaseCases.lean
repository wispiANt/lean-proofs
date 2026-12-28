module

public import Chord.IndependentTwoTrials
public import Chord.SmallBenchmarkRank
public import Chord.OneTrial

@[expose] public section

open MeasureTheory Set

namespace Chord

def IndependentSharp (d : ℕ) : Prop :=
  ∀ {c x b : ℝ}, 1 ≤ c → x ∈ Ioo 0 (d : ℝ) → 0 ≤ b →
    ∀ {m : Fin d → ℝ} (μ : ∀ i, UnitLaw (m i)), x ≤ (∑ i, m i)-c*b →
      independentLowerTail μ b ≤ V d c (x/c) ∧
      (independentLowerTail μ b = V d c (x/c) → ∀ i, (μ i).Bernoulli)

theorem independentSharp_one : IndependentSharp 1 := by
  intro c x b hc hx hb m μ hx'
  let P := Measure.pi (fun i => (μ i).measure)
  let Y (i : Fin 1) (y : Fin 1 → ℝ) := y i
  have hEval (i : Fin 1) : MeasurePreserving (Y i) P (μ i).measure :=
    measurePreserving_eval _ i
  have hRange (i : Fin 1) : ∀ᵐ y ∂P, Y i y ∈ Icc (0 : ℝ) 1 :=
    (hEval i).quasiMeasurePreserving.ae (μ i).support
  have hMean (i : Fin 1) : (∫ y, Y i y ∂P) = m 0 := by
    have he : i = 0 := Subsingleton.elim _ _
    rw [he, ← (μ 0).mean, ← (hEval 0).map_eq]
    exact (integral_map (hEval 0).measurable.aemeasurable aestronglyMeasurable_id).symm
  have hc₀ := zero_lt_one.trans_le hc
  have hl : 0 < x/c := div_pos hx.1 hc₀
  have hV : 0 < V 1 c (x/c) := by
    apply V_pos_of_deficit_lt_dim hc hl
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ hc₀.ne']
    exact hx.2
  have hbound := iid_bound_one P hc hl Y (fun i => (hEval i).measurable) hRange hMean
  dsimp only at hbound
  let B := (1 : ℕ)*m 0/c-x/c
  have hbB : b ≤ B := by
    dsimp [B]
    rw [← sub_div, le_div_iff₀ hc₀]
    simpa [Fin.sum_univ_one, mul_comm] using (show c*b ≤ m 0-x by
      have hx'' := hx'
      rw [Fin.sum_univ_one] at hx''
      linarith only [hx''])
  have hmono : independentLowerTail μ b ≤ P.real {y | ∑ i, Y i y ≤ B} :=
    measureReal_mono (fun _ hy => (show _ ≤ b from hy).trans hbB)
  refine ⟨hmono.trans hbound.1,fun he i => ?_⟩
  have hE : P.real {y | ∑ i, Y i y ≤ B} = V 1 c (x/c) :=
    le_antisymm hbound.1 (he ▸ hmono)
  have h := ((hbound.2 hV hE).1 i)
  have hmeas : MeasurableSet ({0,1} : Set ℝ) := (measurableSet_singleton 1).insert 0
  have h' := (ae_map_iff (hEval i).measurable.aemeasurable hmeas).mpr h
  rw [(hEval i).map_eq] at h'
  exact h'

theorem independentSharp_two : IndependentSharp 2 := by
  intro c x b hc hx _ m μ hx'
  have hc₀ := zero_lt_one.trans_le hc
  have hV := V_eq_star_of_two_or_three (d := 2) (Or.inl rfl)
    hc (div_pos hx.1 hc₀) (by rw [← mul_div_assoc, mul_div_cancel_left₀ _ hc₀.ne']; exact hx.2.le)
  rw [hV,← mul_div_assoc, mul_div_cancel_left₀ _ hc₀.ne']
  exact independent_two_trials_star hc hx hx' μ

end Chord
