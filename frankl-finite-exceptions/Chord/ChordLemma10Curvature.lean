module

public import Chord.ChordFiniteCurvature
public import Chord.ChordVarianceBoundFromPointwise
public import Chord.ChordNegativeCurvatureDeriv
public import Chord.ChordLevelReciprocalInterpolation
public import Chord.ChordLowDeficitVarianceSign
public import Chord.UpperECOriginModel

@[expose] public section

open Set

namespace Chord.AnalyticKernel

/-- Multipliers for the two curvature integrals. κ agrees with `finite`, the other four are chosen to widen the margins. -/
noncomputable def NegativeCurvatureData.refined (m : ℝ) : NegativeCurvatureData :=
  ⟨8/5-(6/25)*m,1523/5000-(383/1000)*m,8/625-(29/2500)*m,66/625+(16/125)*m,51/5000-(1/500)*m⟩

theorem refined_κ (m : ℝ) : (NegativeCurvatureData.refined m).κ = (NegativeCurvatureData.finite m).κ := by
  simp only [NegativeCurvatureData.refined,NegativeCurvatureData.finite]

noncomputable def chordPointwiseE (d : ℕ) (m δ V : ℝ) (lower pos : Bool) (a : ℝ) : Prop :=
  let s := if pos then a else -a
  let p : CurveParameters := (m,δ,V)
  let η := (curveJ m δ s-1/2)/s
  if lower then
    0 ≤ η-lowerEBound m δ+
      curveAffineCorrection d p (lowerEOriginA₀ pos m) (lowerEOriginA₁ pos m) s
  else
    0 ≤ upperEBound m δ-η+
      curveAffineCorrection d p (originUpperEA₀ pos m) (originUpperEA₁ pos m) s

noncomputable def chordPointwiseC (d : ℕ) (m δ V : ℝ) (pos : Bool) (a : ℝ) : Prop :=
  let s := if pos then a else -a
  let p : CurveParameters := (m,δ,V)
  let B := 1-curveJ m δ s+kernelRatio m s/s
  let S := if pos then a*lowerEBound m δ else -a*upperEBound m δ
  0 ≤ 2*B+S-(NegativeCurvatureData.finite m).κ+
    curveAffineCorrection d p (originCA₀ pos m) (originCA₁ pos m) s

structure ChordLemma10CurvatureTests (d : ℕ) (m δ V : ℝ) : Prop where
  e : ∀ (lower pos : Bool) (a : ℝ), 0 < a → chordPointwiseE d m δ V lower pos a
  c : ∀ (pos : Bool) (a : ℝ), 0 < a → chordPointwiseC d m δ V pos a
  k₁ : ∀ a ∈ Ioi (0 : ℝ), 0 ≤ (NegativeCurvatureData.refined m).first d (m,δ,V) a
  k₂ : ∀ a ∈ Ioi (0 : ℝ), 0 ≤ (NegativeCurvatureData.refined m).secondSlope d (m,δ,V) a

theorem finiteChordLevel_curvature_nonneg_of_lemma10_tests {d : ℕ} (hd : 0 < d)
    {m V L : ℝ} (hm : m ∈ Ioo (0 : ℝ) (1/2)) (hV : 0 < V) (hL : 0 < L)
    (hD : 0 < levelDifferential d L m V (0,1))
    (hTest : ChordLemma10CurvatureTests d m (chordLevelDeficit d m (V/(d : ℝ)) L) V) :
    0 ≤ V^2*deriv (fun v => levelDifferential d L m v (0,1)) V+
      2*V*levelDifferential d L m V (0,1) := by
  let δ := chordLevelDeficit d m (V/(d : ℝ)) L
  let p : CurveParameters := (m,δ,V)
  let E := V*levelDifferential d L m V (0,1)
  let K := NegativeCurvatureData.refined m
  have hm' : m ∈ Ioo (0 : ℝ) 1 := ⟨hm.1,hm.2.trans (by norm_num)⟩
  have hlower : lowerEBound m δ ≤ E := by
    have h := finiteChordLevel_varianceBound_of_pointwise (E := lowerEBound m δ) (sign := 1) hd hm' hV hL
      (fun pos => lowerEOriginA₀ pos m) (fun pos => lowerEOriginA₁ pos m)
      (fun pos a ha => by simpa only [chordPointwiseE,ite_true,one_mul] using hTest.e true pos a ha)
    change 0 ≤ 1*(E-lowerEBound m δ) at h
    linarith only [h]
  have hupper : E ≤ upperEBound m δ := by
    have h := finiteChordLevel_varianceBound_of_pointwise (E := upperEBound m δ) (sign := -1) hd hm' hV hL
      (fun pos => originUpperEA₀ pos m) (fun pos => originUpperEA₁ pos m)
      (fun pos a ha => by simpa only [chordPointwiseE,Bool.false_eq_true,ite_false,neg_one_mul,neg_sub] using hTest.e false pos a ha)
    change 0 ≤ -1*(E-upperEBound m δ) at h
    linarith only [h]
  have hC (pos : Bool) (a : ℝ) (ha : 0 < a) :
      let s := if pos then a else -a
      0 ≤ 2*curveW d m V s+E*s-K.κ+
        curveAffineCorrection d p (originCA₀ pos m-2) (originCA₁ pos m) s := by
    intro s
    let B := 1-curveJ m δ s+kernelRatio m s/s
    let S := if pos then a*lowerEBound m δ else -a*upperEBound m δ
    have hc := hTest.c pos a ha
    change 0 ≤ 2*B+S-(NegativeCurvatureData.finite m).κ+curveAffineCorrection d p (originCA₀ pos m) (originCA₁ pos m) s at hc
    rw [← refined_κ m] at hc
    have hS : S ≤ E*s := by
      cases pos
      · simpa only [S,s,Bool.false_eq_true,ite_false,neg_mul,mul_neg,mul_comm E a] using
          neg_le_neg (mul_le_mul_of_nonneg_left hupper ha.le)
      · simpa only [S,s,ite_true,mul_comm E a] using (mul_le_mul_of_nonneg_left hlower ha.le)
    calc
      0 ≤ 2*B+S-K.κ+curveAffineCorrection d p (originCA₀ pos m) (originCA₁ pos m) s := hc
      _ ≤ 2*B+E*s-K.κ+curveAffineCorrection d p (originCA₀ pos m) (originCA₁ pos m) s := by
        linarith only [hS]
      _ = _ := by
        dsimp only [curveAffineCorrection,p,B]
        ring
  exact finiteChordLevel_curvature_nonneg_of_pointwise hd hm hV hL hD K
    (fun pos => originCA₀ pos m-2) (fun pos => originCA₁ pos m) hC hTest.k₁
    (K.monotoneOn_second_of_slope hV.le (fun a ha => hTest.k₂ a ha))

theorem finiteChordLevel_reciprocal_interpolation_of_lemma10_tests {d : ℕ} (hd : 0 < d)
    {m L u v x θ δ : ℝ} (hm : m ∈ Ioo (0 : ℝ) (1/2)) (hL : 0 < L)
    (hu : 0 < u) (hux : u ≤ x) (hxv : x ≤ v) (huv : u < v)
    (hθ : θ ∈ Icc 0 1) (hrec : x⁻¹ = (1-θ)*u⁻¹+θ*v⁻¹)
    (hPoint : ∀ t ∈ Ioo u v, (2-m)/3 ≤ chordLevelDeficit d m (t/(d : ℝ)) L →
      ChordLemma10CurvatureTests d m (chordLevelDeficit d m (t/(d : ℝ)) L) t)
    (hx : δ < chordLevelDeficit d m (x/(d : ℝ)) L)
    (hbranch : chordLevelDeficit d m (u/(d : ℝ)) L < chordLevelDeficit d m (x/(d : ℝ)) L ∨ δ = 1) :
    δ < (1-θ)*chordLevelDeficit d m (u/(d : ℝ)) L+
      θ*chordLevelDeficit d m (v/(d : ℝ)) L := by
  apply finiteChordLevel_reciprocal_interpolation hd hm hL hu hux hxv huv hθ hrec ?_ hx hbranch
  intro t ht hD
  have ht₀ := hu.trans ht.1
  have hG : (2-m)/3 ≤ chordLevelDeficit d m (t/(d : ℝ)) L := by
    by_contra! h
    exact (not_lt_of_ge hD.le) (finiteChordLevel_varianceDerivative_neg hd hm ht₀ hL h.le)
  exact finiteChordLevel_curvature_nonneg_of_lemma10_tests hd hm ht₀ hL hD (hPoint t ht hG)

end Chord.AnalyticKernel
