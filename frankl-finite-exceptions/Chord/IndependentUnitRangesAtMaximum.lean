module

public import Chord.IndependentThinning
public import Chord.IndependentWeightedBernoulli
public import Chord.QuotaRangeOptimization
public import Chord.IndependentReductionThreshold
public import Chord.QuotaOptimalFace
public import Chord.IndependentFractionalOptimum

@[expose] public section

/-! Through dimension six, deletion, merging, and strict exclusion of the
fractional vertices force unit ranges at a weighted maximizing law. -/

open MeasureTheory ProbabilityTheory Set unitInterval

namespace Chord

private theorem weightedBernoulli_support {p : I} {w : ℝ} (hw : w ∈ Icc 0 1) :
    ∀ᵐ y ∂(weightedBernoulliUnit p hw).measure, 0 ≤ y ∧ y ≤ w := by
  change ∀ᵐ y ∂Ber(w,0,p), 0 ≤ y ∧ y ≤ w
  rw [bernoulliMeasure_def]
  exact ae_add_measure_iff.mpr ⟨Measure.ae_smul_measure (by simp [hw.1]) _,
    Measure.ae_smul_measure (by simp [hw.1]) _⟩

theorem weighted_maximum_unit_ranges_of_reduction {n : ℕ} (hd : n+2 ≤ 6) (p : Fin (n+2) → I)
    {w : Fin (n+2) → ℝ} (hw : ∀ i, w i ∈ Icc (0 : ℝ) 1)
    {c x b : ℝ} (hc : 1 ≤ c) (hx : x ∈ Ioo 0 ((n+2 : ℕ) : ℝ))
    (hb : b ∈ Icc 0 ((n+2 : ℕ) : ℝ)) (hdef : x ≤ (∑ i, (p i : ℝ)*w i)-c*b)
    (hred : ExcludesReducedDimension (n+1) c x
      (independentLowerTail (fun i => weightedBernoulliUnit (p i) (hw i)) b))
    (hval : V (n+2) c (x/c) ≤ independentLowerTail (fun i => weightedBernoulliUnit (p i) (hw i)) b)
    (hmax : ∀ (m : Fin (n+2) → ℝ) (μ : ∀ i, UnitLaw (m i)) (z : ℝ),
      z ∈ Icc 0 ((n+2 : ℕ) : ℝ) → x ≤ (∑ i, m i)-c*z →
      independentLowerTail μ z ≤ independentLowerTail (fun i => weightedBernoulliUnit (p i) (hw i)) b) :
    ∀ i, w i = 1 := by
  classical
  let d := n+2
  let A := (Finset.univ : Finset (Finset (Fin d))).filter fun T => (∑ i ∈ T, w i) ≤ b
  let φ := quotaDeficitLinear (fun i => (p i : ℝ)) c
  let M := independentLowerTail (fun i => weightedBernoulliUnit (p i) (hw i)) b
  have hA : A.Nonempty := ⟨∅,by simp [A,hb.1]⟩
  have hwb : (w,b) ∈ quotaPolytope A :=
    ⟨hw,by simpa [d] using hb,fun T hT => (Finset.mem_filter.mp hT).2⟩
  have hdata (v : Fin d → ℝ) (z : ℝ) (h : (v,z) ∈ quotaPolytope A) (hdef' : x ≤ φ (v,z)) :
      independentLowerTail (fun i => weightedBernoulliUnit (p i) (h.1 i)) z = M ∧ φ (v,z) = x := by
    let m (i : Fin d) := (p i : ℝ)*v i
    let μ (i : Fin d) := weightedBernoulliUnit (p i) (h.1 i)
    have hB : z ∈ Icc (0 : ℝ) (d : ℝ) := by simpa [d] using h.2.1
    have he := weightedBernoulli_lowerTail_mono_accepted p hw h.1
      (fun T hT => h.2.2 T (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hT⟩))
    have hD : x ≤ (∑ i, m i)-c*z := by simpa only [φ,quotaDeficitLinear_apply] using hdef'
    have hh := hmax m μ z hB hD
    have hprob : independentLowerTail μ z = M := le_antisymm hh he
    have hOpt (m' : Fin d → ℝ) (ν : ∀ i, UnitLaw (m' i))
        (hdef'' : x ≤ (∑ i, m' i)-c*z) : independentLowerTail ν z ≤ independentLowerTail μ z := by
      rw [hprob]
      exact hmax m' ν z hB hdef''
    have hEQ := independent_optimum_deficit_eq μ hc hx.1 hB.1 hD hOpt
    exact ⟨hprob,by simpa only [φ,quotaDeficitLinear_apply] using hEQ⟩
  have hD : x ≤ φ (w,b) := by simpa only [φ,quotaDeficitLinear_apply] using hdef
  have he : φ (w,b) = x := (hdata w b hwb hD).2
  have hφ : ∀ q ∈ quotaPolytope A, φ q ≤ φ (w,b) := by
    intro q hq
    by_contra! h'
    rw [he] at h'
    rcases q with ⟨v,z⟩
    exact h'.ne' (hdata v z hq h'.le).2
  apply quota_optimal_unit_ranges A (fun i => (p i : ℝ)) c hwb hφ
  intro q hq hqMax
  rcases q with ⟨v,z⟩
  have hz : z ∈ Icc (0 : ℝ) (d : ℝ) := by simpa [d] using hq.1.2.1
  let m (i : Fin d) := (p i : ℝ)*v i
  let μ (i : Fin d) := weightedBernoulliUnit (p i) (hq.1.1 i)
  have hD' : x ≤ φ (v,z) := hD.trans (hqMax (w,b) hwb)
  have hDm : x ≤ (∑ i, m i)-c*z := by simpa only [φ,quotaDeficitLinear_apply] using hD'
  have hp' : independentLowerTail μ z = M := (hdata v z hq.1 hD').1
  have hvp (i : Fin d) : 0 < v i := by
    by_contra! h
    have hzero : v i = 0 := le_antisymm h (hq.1.1 i).1
    have hi : ∀ᵐ y ∂(μ i).measure, y = 0 :=
      (weightedBernoulli_support (hq.1.1 i)).mono (fun _ h => le_antisymm (h.2.trans_eq hzero) h.1)
    have hstrict := hred.lt_of_constant hc μ hDm i hi
    exact hstrict.ne hp'
  have hpair (i j : Fin d) (hne : i ≠ j) : 1 < v i+v j := by
    by_contra! h
    have hij : ∀ᵐ y ∂((μ i).measure.prod (μ j).measure), y.1+y.2 ≤ 1 := by
      have hw₁ := (Measure.quasiMeasurePreserving_fst :
        QuasiMeasurePreserving Prod.fst ((μ i).measure.prod (μ j).measure) (μ i).measure).ae
        (weightedBernoulli_support (p := p i) (hq.1.1 i))
      have hw₂ := (Measure.quasiMeasurePreserving_snd :
        QuasiMeasurePreserving Prod.snd ((μ i).measure.prod (μ j).measure) (μ j).measure).ae
        (weightedBernoulli_support (p := p j) (hq.1.1 j))
      filter_upwards [hw₁,hw₂] with y hy ht
      exact (add_le_add hy.2 ht.2).trans h
    have hstrict := hred.lt_of_pair μ hDm hne hij
    exact hstrict.ne hp'
  have hnotmax : z < (d : ℝ) := by
    have hsum : (∑ i, m i) ≤ (d : ℝ) := by
      calc
        _ ≤ ∑ i : Fin d, (1 : ℝ) := Finset.sum_le_sum (fun i _ => (μ i).mean_mem.2)
        _ = _ := by simp
    have h := mul_le_mul_of_nonneg_right hc hz.1
    linarith only [hDm,h,hx.1,hsum]
  obtain ⟨T,hT,htight⟩ := quota_maximizer_has_tight_set A hA (zero_lt_one.trans_le hc) hq.1 hqMax
  have hcard : Fintype.card (Fin d) ≤ 6 := by simpa [d] using hd
  rcases hz.1.eq_or_lt with hzero | hpos
  · have hall (T : Finset (Fin d)) (hT : T ∈ A) : T = ∅ := by
      have h := hq.1.2.2 T hT
      rw [← hzero] at h
      by_contra hne
      obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      exact (hvp i).not_ge ((Finset.single_le_sum (fun j _ => (hq.1.1 j).1) hi).trans h)
    intro i
    have hnot : ¬ v i < 1 := by
      intro h
      exact not_extreme_of_common_tight_cardinality (k := 0) A hq.1 hvp (by simpa [d] using hnotmax)
        (fun _ => rfl) (fun U hU _ => by simp [hall U hU]) ⟨i,h⟩ hq
    exact le_antisymm (hq.1.1 i).2 (le_of_not_gt hnot)
  · obtain hunit | hfrac := quotaVertex_classification_of_card_le_six hcard hq hvp hpos
      (by simpa [d] using hnotmax) hpair ⟨T,hT,htight⟩
    · exact hunit.1
    · obtain ⟨hd₆,hquota,P,hP,hu,hf⟩ := hfrac
      have hn' : n = 4 := by
        have he : n+2 = 6 := by simpa [d] using hd₆
        omega
      subst n
      have hred' : ExcludesReducedDimension 5 c x (independentLowerTail μ z) := hp'.symm ▸ hred
      have hmax' (p' : Fin 6 → I) (hpdef : x ≤ (∑ i, (p' i : ℝ)*v i)-c*z) :
          independentLowerTail (fun i => weightedBernoulliUnit (p' i) (hq.1.1 i)) z ≤
            independentLowerTail μ z := by
        rw [hp']
        exact hmax _ _ z hz hpdef
      exact (weighted_maximum_no_fractional_six p hq.1.1 hc hx hDm hred' hmax'
        (hval.trans_eq hp'.symm) hquota P hP hu hf).elim

end Chord
