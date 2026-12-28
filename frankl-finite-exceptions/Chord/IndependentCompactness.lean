module

public import Chord.IndependentMovedLaw
public import Chord.IndependentQuota

@[expose] public section

/-! Attainment of the heterogeneous bound at fixed minimum deficit.
A continuous shift turns the moving quota into a fixed closed quota. -/

open MeasureTheory Filter Set
open scoped unitInterval Topology

namespace Chord

private noncomputable def realLawOfUnit {m : ℝ} (μ : UnitLaw m) : ProbabilityMeasure I :=
  let clamp := Set.projIcc (0 : ℝ) 1 zero_le_one
  ⟨μ.measure.map clamp, ⟨by
    rw [Measure.map_apply continuous_projIcc.measurable MeasurableSet.univ,
      Set.preimage_univ,measure_univ]⟩⟩

private theorem toRealLaw_realLawOfUnit {m : ℝ} (μ : UnitLaw m) :
    toRealLaw (realLawOfUnit μ) = μ.measure := by
  let clamp := Set.projIcc (0 : ℝ) 1 zero_le_one
  rw [toRealLaw, show (realLawOfUnit μ : Measure I) = μ.measure.map clamp from rfl,
    Measure.map_map measurable_subtype_coe continuous_projIcc.measurable]
  calc
    _ = μ.measure.map id := by
      apply Measure.map_congr
      filter_upwards [μ.support] with x hx
      change (clamp x : ℝ) = x
      simp [clamp,Set.projIcc_of_mem _ hx]
    _ = μ.measure := Measure.map_id

private noncomputable def meanOfRealLaw (ρ : ProbabilityMeasure I) : ℝ :=
  ∫ x, x ∂toRealLaw ρ

private noncomputable def unitLawOfRealLaw (ρ : ProbabilityMeasure I) :
    UnitLaw (meanOfRealLaw ρ) :=
  ⟨toRealLaw ρ,inferInstance,toRealLaw_support ρ,rfl⟩

private theorem movedIndependentLaw_cutoff {d : ℕ} {p : (Fin d → ProbabilityMeasure I) × ℝ}
    (hp : p.2 ≤ (d : ℝ)) :
    (movedIndependentLaw p).real (Iic (d : ℝ)) =
      independentLowerTail (fun i => unitLawOfRealLaw (p.1 i)) p.2 := by
  unfold movedIndependentLaw independentLowerTail
  have hsum : Measurable (fun y : Fin d → ℝ => (∑ i, y i)+max 0 ((d : ℝ)-p.2)) :=
    (measurable_iidSum d).add_const _
  rw [map_measureReal_apply hsum measurableSet_Iic]
  congr 1
  ext y
  change (∑ i, y i)+max 0 ((d : ℝ)-p.2) ≤ d ↔ (∑ i, y i) ≤ p.2
  rw [max_eq_right (sub_nonneg.mpr hp), ← le_sub_iff_add_le]
  have h : (d : ℝ)-((d : ℝ)-p.2) = p.2 := by ring
  rw [h]

theorem exists_maximizingIndependent {d : ℕ} {c x : ℝ}
    {m : Fin d → ℝ} (ν : ∀ i, UnitLaw (m i))
    {b : ℝ} (hb : b ∈ Icc 0 (d : ℝ)) (hdef : x ≤ (∑ i, m i)-c*b) :
    ∃ (m' : Fin d → ℝ) (μ : ∀ i, UnitLaw (m' i)) (b' : ℝ),
      b' ∈ Icc 0 (d : ℝ) ∧ x ≤ (∑ i, m' i)-c*b' ∧
      ∀ (m'' : Fin d → ℝ) (η : ∀ i, UnitLaw (m'' i)) (z : ℝ), z ∈ Icc 0 (d : ℝ) →
        x ≤ (∑ i, m'' i)-c*z → independentLowerTail η z ≤ independentLowerTail μ b' := by
  let T := (Fin d → ProbabilityMeasure I) × ℝ
  let M (p : T) := ∑ i, meanOfRealLaw (p.1 i)
  let K := {p : T | p.2 ∈ Icc 0 (d : ℝ) ∧ x ≤ M p-c*p.2}
  have hM : Continuous M := continuous_finsetSum _ fun i _ =>
    (continuous_toRealLaw_integral id continuous_id).comp ((continuous_apply i).comp continuous_fst)
  have hK : IsCompact K := by
    have H : IsCompact (univ ×ˢ Icc (0 : ℝ) (d : ℝ) : Set T) := isCompact_univ.prod isCompact_Icc
    have H' : IsClosed {p : T | x ≤ M p-c*p.2} :=
      isClosed_le continuous_const (hM.sub (continuous_const.mul continuous_snd))
    have he : K = (univ ×ˢ Icc 0 (d : ℝ)) ∩ {p : T | x ≤ M p-c*p.2} := by
      ext p
      change (p.2 ∈ Icc 0 (d : ℝ) ∧ x ≤ M p-c*p.2) ↔
        ((p.1 ∈ univ ∧ p.2 ∈ Icc 0 (d : ℝ)) ∧ x ≤ M p-c*p.2)
      simp
    exact he ▸ H.inter_right H'
  let lift {r : Fin d → ℝ} (η : ∀ i, UnitLaw (r i)) (z : ℝ) : T :=
    (fun i => realLawOfUnit (η i),z)
  have hLift {r : Fin d → ℝ} (η : ∀ i, UnitLaw (r i)) (z : ℝ) :
      M (lift η z) = ∑ i, r i := by
    apply Finset.sum_congr rfl
    intro i _
    change (∫ y, y ∂toRealLaw (realLawOfUnit (η i))) = r i
    rw [toRealLaw_realLawOfUnit, (η i).mean]
  have hL {r : Fin d → ℝ} (η : ∀ i, UnitLaw (r i)) (z : ℝ) (hz : z ∈ Icc 0 (d : ℝ))
      (hx : x ≤ (∑ i, r i)-c*z) : lift η z ∈ K := by
    refine ⟨hz,?_⟩
    rw [hLift]
    exact hx
  have hCut {r : Fin d → ℝ} (η : ∀ i, UnitLaw (r i)) (z : ℝ) (hz : z ≤ (d : ℝ)) :
      (movedIndependentLaw (lift η z)).real (Iic (d : ℝ)) = independentLowerTail η z := by
    have Hcut := movedIndependentLaw_cutoff (p := lift η z) hz
    have Hlaw : (fun i => toRealLaw ((lift η z).1 i)) = (fun i => (η i).measure) :=
      funext fun i => toRealLaw_realLawOfUnit (η i)
    unfold independentLowerTail at Hcut ⊢
    change _ = (Measure.pi (fun i => toRealLaw ((lift η z).1 i))).real _ at Hcut
    rwa [Hlaw] at Hcut
  obtain ⟨q,hq,hmax⟩ := UpperSemicontinuousOn.exists_isMaxOn ⟨lift ν b,hL ν b hb hdef⟩ hK
    ((movedIndependentLaw_upperSemicontinuous d).upperSemicontinuousOn K)
  refine ⟨fun i => meanOfRealLaw (q.1 i),fun i => unitLawOfRealLaw (q.1 i),q.2,hq.1,hq.2,
    fun r η z hz hx => ?_⟩
  have h := hmax (hL η z hz hx)
  change (movedIndependentLaw (lift η z)).real (Iic (d : ℝ)) ≤
    (movedIndependentLaw q).real (Iic (d : ℝ)) at h
  rwa [hCut η z hz.2,movedIndependentLaw_cutoff hq.1.2] at h

end Chord
