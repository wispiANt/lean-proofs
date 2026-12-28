module

public import Chord.IndependentReduction
public import Chord.IndependentCompactness

@[expose] public section

/-! An attained heterogeneous maximum can also be attained by independent
two-point laws. Each replacement preserves its coordinate mean. -/

open MeasureTheory Set

namespace Chord

private theorem exists_twoPoint_replacement_ge {n : ℕ} {m : Fin (n+1) → ℝ}
    (μ : ∀ i, UnitLaw (m i)) (b : ℝ) (i : Fin (n+1)) :
    ∃ ν : UnitLaw (m i), ν.TwoPoint ∧ independentLowerTail μ b ≤
      independentLowerTail (Function.update μ i ν) b := by
  classical
  by_cases hμ : (μ i).TwoPoint
  · exact ⟨μ i,hμ,by simp only [Function.update_eq_self,le_refl]⟩
  by_contra! hnone
  let p := independentLowerTail μ b
  have hm := (μ i).mean_interior_of_not_twoPoint hμ
  obtain ⟨f,hf,hE⟩ := independentLowerTail_replace μ b i
  have hmean : (∫ z, f z ∂(μ i).measure) = p := by
    simpa only [p,Function.update_eq_self] using (hE (μ i)).symm
  let η := UnitLaw.point (Ioo_subset_Icc_self hm)
  have hη : (∫ z, f z ∂η.measure) = f (m i) := by
    change (∫ z, f z ∂Measure.dirac (m i)) = f (m i)
    rw [integral_dirac]
  have hd : f (m i) < p := by
    have h := hnone η (UnitLaw.point_twoPoint _)
    rw [hE,hη] at h
    exact h
  have htest (a u : ℝ) (ha : 0 ≤ a) (ha' : a < m i) (hu' : m i < u) (hu : u ≤ 1) :
      (u-m i)*f a+(m i-a)*f u < (u-a)*p := by
    obtain ⟨ν,hν,_,hi⟩ := exists_twoPoint_UnitLaw ha ha' hu' hu
    have h := hnone ν hν
    rw [hE,hi] at h
    change (u-m i)*f a+(m i-a)*f u < (u-a)*independentLowerTail μ b
    rw [mul_comm (u-a)]
    exact (div_lt_iff₀ (sub_pos.mpr (ha'.trans hu'))).mp h
  have hB := (integral_bound_of_two_point_tests (μ i).measure (μ i).support f (hf _)
    (μ i).mean hm.1 hm.2 hd (fun a u ha ha' hu' hu => (htest a u ha ha' hu' hu).le)
    (fun a u ha ha' hu' hu _ => htest a u ha ha' hu' hu)).2 hmean
  exact hμ ⟨0,1,hB.mono fun _ h => by simpa only [mem_insert_iff,mem_singleton_iff] using h⟩

theorem exists_twoPoint_product_ge {n : ℕ} {m : Fin (n+1) → ℝ}
    (μ : ∀ i, UnitLaw (m i)) (b : ℝ) :
    ∃ ν : ∀ i, UnitLaw (m i), (∀ i, (ν i).TwoPoint) ∧ independentLowerTail μ b ≤
      independentLowerTail ν b := by
  classical
  have h (S : Finset (Fin (n+1))) (η : ∀ i, UnitLaw (m i))
      (hη : ∀ i ∉ S, (η i).TwoPoint) :
      ∃ ν : ∀ i, UnitLaw (m i), (∀ i, (ν i).TwoPoint) ∧ independentLowerTail η b ≤
        independentLowerTail ν b := by
    induction S using Finset.induction_on generalizing η with
    | empty =>
      exact ⟨η,fun i => hη i (Finset.notMem_empty i),le_rfl⟩
    | @insert i S hi ih =>
      obtain ⟨ξ,hξ,hprob⟩ := exists_twoPoint_replacement_ge η b i
      have hnew (j : Fin (n+1)) (hj : j ∉ S) : (Function.update η i ξ j).TwoPoint := by
        by_cases he : j = i
        · subst j
          simpa only [Function.update_self] using hξ
        · simpa only [Function.update_of_ne he] using hη j (by simp [he,hj])
      obtain ⟨ν,hν,h'⟩ := ih (Function.update η i ξ) hnew
      exact ⟨ν,hν,hprob.trans h'⟩
  exact h Finset.univ μ (fun i hi => False.elim (hi (Finset.mem_univ i)))

theorem exists_maximizingIndependent_twoPoint {n : ℕ} {c x : ℝ}
    {m : Fin (n+1) → ℝ} (ν : ∀ i, UnitLaw (m i))
    {b : ℝ} (hb : b ∈ Icc 0 ((n+1 : ℕ) : ℝ)) (hdef : x ≤ (∑ i, m i)-c*b) :
    ∃ (m' : Fin (n+1) → ℝ) (μ : ∀ i, UnitLaw (m' i)) (b' : ℝ),
      (∀ i, (μ i).TwoPoint) ∧ b' ∈ Icc 0 ((n+1 : ℕ) : ℝ) ∧ x ≤ (∑ i, m' i)-c*b' ∧
      ∀ (m'' : Fin (n+1) → ℝ) (η : ∀ i, UnitLaw (m'' i)) (z : ℝ),
        z ∈ Icc 0 ((n+1 : ℕ) : ℝ) → x ≤ (∑ i, m'' i)-c*z →
          independentLowerTail η z ≤ independentLowerTail μ b' := by
  obtain ⟨m',μ,b',hb',hdef',hmax⟩ := exists_maximizingIndependent ν hb hdef
  obtain ⟨η,hη,hp⟩ := exists_twoPoint_product_ge μ b'
  exact ⟨m',η,b',hη,hb',hdef',fun m'' ξ z hz hx => (hmax m'' ξ z hz hx).trans hp⟩

end Chord
