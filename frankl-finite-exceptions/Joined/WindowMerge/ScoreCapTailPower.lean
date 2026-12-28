module

public import Joined.WindowMerge.MeasuredTailExcess

@[expose] public section

open MeasureTheory Set Filter
namespace WindowMerge
theorem score_cap_absolute_tail_power {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (J S : Ω → ℝ) (hJ : Measurable J) (hS : Measurable S)
    (R U p : ℝ) (hR : 0 ≤ R) (hRU : R ≤ U) (hp : 1 ≤ p)
    (hJu : ∀ᵐ x ∂μ, |J x| ≤ U) (hSu : ∀ᵐ x ∂μ, |S x| ≤ U)
    (W : Ω → ℝ → ℝ) (P : Ω → ℝ → Prop) (m : ℝ)
    (err : ℝ → ℝ) (hi : IntervalIntegrable (fun z => p*z^(p-1)*err z) volume (R/2) U)
    (hup : ∀ t ∈ Icc (R/2) U, ∀ x, t < J x → -m ≤ W x t)
    (hlo : ∀ t ∈ Icc (R/2) U, ∀ x, P x (-t) → 1 < W x (-t) → -t ≤ J x)
    (he : ∀ t ∈ Icc (R/2) U, μ.real {x | -m ≤ W x t} +
      (μ.real {x | -t ≤ S x ∧ ¬ P x (-t)} + μ.real {x | W x (-t) ≤ 1}) ≤ err t) :
    (∫ x, if R < |J x| then |J x|^p else 0 ∂μ) ≤
      2*((∫ x, if R/2 < |S x| then |S x|^p else 0 ∂μ)+
        (∫ z in R/2..U, p*z^(p-1)*err z)) := by
  have hj : Measurable (fun x => |J x|) := continuous_abs.measurable.comp hJ
  have hs : Measurable (fun x => |S x|) := continuous_abs.measurable.comp hS
  apply measured_tail_power_transfer_ae μ μ _ _ hj hs R U p hR hRU hp hJu hSu err hi
  have ha : ∀ᵐ t ∂volume, μ {x | |J x| = t} = 0 := by
    have h : volume {t | 0 < μ {x | |J x| = t}} = 0 :=
      (Measure.countable_meas_level_set_pos hj).measure_zero _
    filter_upwards [ae_iff.mpr (show volume {t | ¬ ¬ 0 < μ {x | |J x| = t}} = 0 by simpa only [not_not] using h)]
      with t ht
    exact nonpos_iff_eq_zero.mp (le_of_not_gt ht)
  filter_upwards [ae_restrict_of_ae ha,ae_restrict_mem (μ := volume) measurableSet_Icc]
    with t ht hz
  let A := {x | |J x| = t}
  let B := {x | t ≤ |S x|}
  let C := {x | -m ≤ W x t}
  let D := {x | -t ≤ S x ∧ ¬ P x (-t)}
  let E := {x | W x (-t) ≤ 1}
  have hsub : {x | t ≤ |J x|} ⊆ A ∪ (B ∪ (C ∪ (D ∪ E))) := by
    intro x hx
    change t ≤ |J x| at hx
    rcases hx.eq_or_lt with h|h
    · exact Or.inl h.symm
    right
    rcases lt_abs.mp h with hu|hu
    · exact Or.inr (Or.inl (hup t hz x hu))
    by_cases hS' : -t ≤ S x
    · right; right
      by_cases hP : P x (-t)
      · exact Or.inr (le_of_not_gt fun hw => by linarith [hlo t hz x hP hw])
      exact Or.inl ⟨hS',hP⟩
    exact Or.inl (show t ≤ |S x| by linarith [neg_le_abs (S x)])
  have hA : μ.real A = 0 := by rw [measureReal_def,show μ A = 0 from ht,ENNReal.toReal_zero]
  have h₁ := (measureReal_mono (μ := μ) hsub).trans ((measureReal_union_le _ _).trans
    (add_le_add le_rfl ((measureReal_union_le _ _).trans
      (add_le_add le_rfl ((measureReal_union_le _ _).trans
        (add_le_add le_rfl (measureReal_union_le _ _)))))))
  rw [hA,zero_add] at h₁
  exact h₁.trans (add_le_add le_rfl (he t hz))
end WindowMerge
