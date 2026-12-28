module

public import Chord.IndependentQuota

@[expose] public section

/-! Lift a bound for independent two-point laws to all independent laws
of the same means, including the unit-Bernoulli equality conclusion. -/

open MeasureTheory Set

namespace Chord

theorem independentLowerTail_of_twoPoint {n : ℕ} {m : Fin (n+1) → ℝ} {b p : ℝ}
    (hbound : ∀ μ : ∀ i, UnitLaw (m i), (∀ i, (μ i).TwoPoint) →
      independentLowerTail μ b ≤ p ∧
      (independentLowerTail μ b = p → ∀ i, (μ i).Bernoulli)) :
    ∀ μ : ∀ i, UnitLaw (m i), independentLowerTail μ b ≤ p ∧
      (independentLowerTail μ b = p → ∀ i, (μ i).Bernoulli) := by
  classical
  have aux (S : Finset (Fin (n+1))) :
      ∀ μ : ∀ i, UnitLaw (m i), (∀ i ∉ S, (μ i).TwoPoint) →
        independentLowerTail μ b ≤ p ∧
        (independentLowerTail μ b = p → ∀ i, (μ i).Bernoulli) := by
    induction S using Finset.induction_on with
    | empty =>
      intro μ hμ
      exact hbound μ (fun i => hμ i (Finset.notMem_empty i))
    | @insert i S hi ih =>
      intro μ hμ
      have hS (j : Fin (n+1)) (hj : j ∉ S) (hne : j ≠ i) : (μ j).TwoPoint :=
        hμ j (by simp [Finset.mem_insert, hne, hj])
      by_cases hμi : (μ i).TwoPoint
      · apply ih μ
        intro j hj
        by_cases he : j = i
        · subst j
          exact hμi
        · exact hS j hj he
      · have hm := (μ i).mean_interior_of_not_twoPoint hμi
        obtain ⟨f, hf, hreplace⟩ := independentLowerTail_replace μ b i
        have htest (ν : UnitLaw (m i)) (hν : ν.TwoPoint) :
            independentLowerTail (Function.update μ i ν) b ≤ p ∧
            (independentLowerTail (Function.update μ i ν) b = p → ν.Bernoulli) := by
          obtain ⟨h₁,h₂⟩ := ih (Function.update μ i ν) (fun j hj => by
            by_cases he : j = i
            · subst j
              simpa only [Function.update_self] using hν
            · simpa only [Function.update_of_ne he] using hS j hj he)
          refine ⟨h₁,fun he => ?_⟩
          simpa only [Function.update_self] using h₂ he i
        have hderac : f (m i) < p := by
          let ν := UnitLaw.point (Ioo_subset_Icc_self hm)
          have hval : independentLowerTail (Function.update μ i ν) b = f (m i) := by
            rw [hreplace]
            change (∫ t, f t ∂Measure.dirac (m i)) = f (m i)
            simp
          obtain ⟨hh,he⟩ := htest ν (UnitLaw.point_twoPoint _)
          rw [hval] at hh he
          exact lt_of_le_of_ne hh (fun h => UnitLaw.point_not_Bernoulli hm (he h))
        have hpair (l u : ℝ) (hl : 0 ≤ l) (hlm : l < m i) (hmu : m i < u) (hu : u ≤ 1) :
            (u-m i)*f l+(m i-l)*f u ≤ (u-l)*p ∧
              ((l ≠ 0 ∨ u ≠ 1) → (u-m i)*f l+(m i-l)*f u < (u-l)*p) := by
          obtain ⟨ν,hν,hB,hint⟩ := exists_twoPoint_UnitLaw hl hlm hmu hu
          obtain ⟨hh,he⟩ := htest ν hν
          rw [hreplace,hint] at hh he
          have hd : 0 < u-l := sub_pos.mpr (hlm.trans hmu)
          simp only [mul_comm (u-l) p]
          refine ⟨(div_le_iff₀ hd).mp hh, fun hne => ?_⟩
          apply (div_lt_iff₀ hd).mp
          exact lt_of_le_of_ne hh (fun h => hB hne (he h))
        have hbound' := integral_bound_of_two_point_tests (μ i).measure (μ i).support f (hf _)
          (μ i).mean hm.1 hm.2 hderac (fun l u hl hlm hmu hu => (hpair l u hl hlm hmu hu).1)
          (fun l u hl hlm hmu hu => (hpair l u hl hlm hmu hu).2)
        have heq : independentLowerTail μ b = ∫ z, f z ∂(μ i).measure := by
          simpa only [Function.update_eq_self] using hreplace (μ i)
        refine ⟨heq.trans_le hbound'.1,fun he => ?_⟩
        have hBi : (μ i).Bernoulli := hbound'.2 (heq.symm.trans he)
        have hTi : (μ i).TwoPoint :=
          ⟨0,1,hBi.mono fun _ h => by simpa only [mem_insert_iff,mem_singleton_iff] using h⟩
        exact (ih μ (fun j hj => by
          by_cases he : j = i
          · subst j
            exact hTi
          · exact hS j hj he)).2 he
  exact fun μ => aux Finset.univ μ (fun i hi => False.elim (hi (Finset.mem_univ i)))

end Chord
