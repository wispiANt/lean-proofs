module

public import Chord.IIDEnvelopeCompactness
public import Chord.BernoulliQuota

@[expose] public section

/-! A continuous envelope bounds the iid maximum on a compact interval
if every interior excess admits a strict improvement at a smaller mean. -/

open MeasureTheory ProbabilityTheory Set unitInterval

namespace Chord

theorem maximizingIIDValue_le_of_descending_excess {d : ℕ} {b : ℝ} {l u : I}
    (hlu : l ≤ u) {F : I → ℝ} (hF : Continuous F)
    (hbase : maximizingIIDValue d b l ≤ F l)
    (hstep : ∀ t ∈ Ioc l u, F t < maximizingIIDValue d b t →
      ∃ r ∈ Ico l t, maximizingIIDValue d b t-F t < maximizingIIDValue d b r-F r) :
    maximizingIIDValue d b u ≤ F u := by
  let E (t : I) := maximizingIIDValue d b t-F t
  have hE : UpperSemicontinuous E := by
    simpa only [E,sub_eq_add_neg,Pi.neg_apply] using
      (upperSemicontinuous_maximizingIIDValue d b).add' hF.neg.upperSemicontinuous
        (fun _ => continuous_add.continuousAt)
  by_contra! h
  have hu : 0 < E u := sub_pos.mpr h
  have hI : (Icc l u).Nonempty := ⟨u,hlu,le_rfl⟩
  obtain ⟨t,ht,htmax⟩ := UpperSemicontinuousOn.exists_isMaxOn hI isCompact_Icc
    (hE.upperSemicontinuousOn (Icc l u))
  have hpos : 0 < E t := hu.trans_le (htmax ⟨hlu,le_rfl⟩)
  have hlt : l < t := by
    apply ht.1.lt_of_ne
    intro he
    have h := sub_pos.mp hpos
    rw [← he] at h
    exact h.not_ge hbase
  obtain ⟨r,hr,hrE⟩ := hstep t ⟨hlt,ht.2⟩ (sub_pos.mp hpos)
  exact hrE.not_ge (htmax ⟨hr.1,hr.2.le.trans ht.2⟩)

theorem iidLowerTail_binomial_at_floor {n k : ℕ} (hk : k ≤ n) (P : Measure ℝ)
    [IsProbabilityMeasure P] (hP : ∀ᵐ y ∂P, y ∈ ({0,1} : Set ℝ)) {m : I}
    (hm : (∫ y, y ∂P) = m) {b : ℝ} (hb₀ : (k : ℝ) ≤ b) (hb₁ : b < (k : ℝ)+1) :
    iidLowerTail (n+1) P b = binCDF (n+1) k m := by
  change (iidSumLaw (n+1) P).real (Iic b) = _
  rw [iidSumLaw_eq_binomial (n+1) P m hP hm]
  exact lowerTail_binomial (by omega : k ≤ n+1) m hb₀ hb₁

end Chord
