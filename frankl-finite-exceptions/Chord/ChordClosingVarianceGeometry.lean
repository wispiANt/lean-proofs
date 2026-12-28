module

public import Chord.ChordFiniteKernelRanges
public import Chord.ChordLemma10Curvature
public import Chord.ChordFiniteVarianceSecant

@[expose] public section

/-! Extract the variance estimates from the pointwise certificates
and apply them along the interval between the endpoint variances. -/

open Set

namespace Chord.AnalyticKernel

def ChordVarianceRangeEstimates (d : ℕ) : Prop :=
  ∀ {m δ V : ℝ}, m ∈ Ioo 0 (1/2) → δ ∈ Icc ((2-m)/3) (28/25) →
    lowerEOriginVariance m δ ≤ V → V/(d : ℝ) ≤ chordRangeVarianceCap m →
    ChordLemma10CurvatureTests d m δ V

theorem chord_closing_variance_from_range_estimates {d : ℕ} (hd : 0 < d)
    {m L Vi Vj : ℝ} (hm : m ∈ Ioo (0 : ℝ) (1/2)) (hL : 0 < L)
    (hVi : 5/6 ≤ Vi) (hViVj : Vi ≤ Vj) (hcap : Vj/(d : ℝ) ≤ chordRangeVarianceCap m)
    (hEst : ChordVarianceRangeEstimates d) :
    let G (V : ℝ) := chordLevelDeficit d m (V/(d : ℝ)) L
    lowerEOriginVariance m (G Vi) ≤ Vi → G Vj ≤ 138/125 →
    (∀ V ∈ Icc Vi Vj, (2-m)/3 ≤ G V → ChordLemma10CurvatureTests d m (G V) V) ∧
    (0 < lowerEBound m (G Vi) →
      lowerEBound m (G Vi)/Vj*(Vj-Vi) ≤ G Vj-G Vi) := by
  intro G hFloor hG
  have hVi₀ : 0 < Vi := by linarith only [hVi]
  have hm' : m ∈ Ioo (0 : ℝ) 1 := ⟨hm.1,hm.2.trans (by norm_num)⟩
  have upper (V : ℝ) (hV : V ∈ Icc Vi Vj) (hδ : G V ∈ Icc ((2-m)/3) (28/25))
      (hF : lowerEOriginVariance m (G V) ≤ V) (hC : V/(d : ℝ) ≤ chordRangeVarianceCap m) :
      V*levelDifferential d L m V (0,1) ≤ upperEBound m (G V) := by
    have hT := hEst hm hδ hF hC
    have h := finiteChordLevel_varianceBound_of_pointwise (E := upperEBound m (G V)) (sign := -1)
      hd hm' (hVi₀.trans_le hV.1) hL
      (fun pos => originUpperEA₀ pos m) (fun pos => originUpperEA₁ pos m)
      (fun pos a ha => by
        simpa only [chordPointwiseE,Bool.false_eq_true,ite_false,neg_one_mul,neg_sub] using hT.e false pos a ha)
    linarith only [h]
  have hR := finiteChordLevel_variance_range hd hm hL hVi hcap hFloor hG
    (fun V hV hδ hF hC => by
      have h := upper V hV hδ hF hC
      norm_num [upperEBound,G] at h ⊢
      exact h)
  have hT (V : ℝ) (hV : V ∈ Icc Vi Vj) (hδ : (2-m)/3 ≤ G V) :
      ChordLemma10CurvatureTests d m (G V) V := by
    have h := hR V hV
    exact hEst hm ⟨hδ,h.1⟩ h.2.1 h.2.2
  refine ⟨hT,?_⟩
  apply finiteChordLevel_variance_secant_lower hd hm hL hVi₀ hViVj
  intro V hV hδ
  have h := finiteChordLevel_varianceBound_of_pointwise (E := lowerEBound m (G V)) (sign := 1)
    hd hm' (hVi₀.trans_le hV.1) hL
    (fun pos => lowerEOriginA₀ pos m) (fun pos => lowerEOriginA₁ pos m)
    (fun pos a ha => by simpa only [chordPointwiseE,ite_true,one_mul] using (hT V hV hδ).e true pos a ha)
  unfold lowerEBound at h
  linarith only [h]

end Chord.AnalyticKernel
