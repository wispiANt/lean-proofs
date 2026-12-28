module

public import Joined.SectionDiscardLaw
public import Joined.SectionEndProjection
public import Joined.SectionFullBridge

@[expose] public section

/-! The Gaussian section of any family covers the family under the
original uniform-row coupling, up to the explicit bridge error. -/

open Set Filter Finset MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace
noncomputable section

namespace Diffuse

def sectionTypedGaussian {T L : Type*} [DecidableEq T] [DecidableEq L] {M : ℕ}
    (type : Finset L → T) (discard : Finset T) (D : Finset (Finset (L ⊕ Fin M)))
    (a : T → ℝ) (σ : ℝ) (err : ℕ → ℝ) (τ : T) : Set (Vec M) :=
  if τ ∈ discard then ∅ else
    gaussianSection (((D.filter fun X => type X.toLeft = τ).image Finset.toRight)) (a τ) σ err

theorem sectionTypedGaussian_isClosed {T L : Type*} [DecidableEq T] [DecidableEq L] {M : ℕ}
    (type : Finset L → T) (discard : Finset T) (D : Finset (Finset (L ⊕ Fin M)))
    (a : T → ℝ) (σ : ℝ) (err : ℕ → ℝ) (τ : T) :
    IsClosed (sectionTypedGaussian type discard D a σ err τ) := by
  unfold sectionTypedGaussian
  split
  · exact isClosed_empty
  · exact gaussianSection_isClosed _ _ _ _

set_option maxHeartbeats 1150000 in
theorem section_full_coverage :
    ∃ C > 0, ∀ (n d r B : ℕ), 8 ≤ r → 0 < n → 0 < d → d ≤ n →
      32*B ≤ d → 4*B*r ≤ n →
      1/(r:ℝ) ≤ (d:ℝ)/n → (d:ℝ)/n ≤ (3/2)/(r:ℝ) →
      ∀ (x : ℝ), 1 ≤ x →
      ∀ {T : Type} [Fintype T] [DecidableEq T] [MeasurableSpace T] [DiscreteMeasurableSpace T]
        (type : Finset (Fin (2*B*r)) → T) (j : T → ℕ) (discard : Finset T),
        (∀ τ ∉ discard, j τ ≤ 4*B ∧ ∀ U, type U = τ → U.card = j τ) →
        (∀ U, type U ∈ discard ↔ 4*B < U.card) →
        let M := n-2*B*r
        let A := ((Finset.univ : Finset (Fin (2*B*r) ⊕ Fin M)).powersetCard d)
        ∀ D : Finset (Finset (Fin (2*B*r) ⊕ Fin M)),
        ∃ (hA : A.Nonempty)
          (μ : Measure (T × Finset (Fin (2*B*r) ⊕ Fin M) × Vec M)),
          let π := sectionFiberPMF A hA (fun X => type X.toLeft)
          let Q := π.toMeasure.prod (stdGaussian (Vec M))
          let σ := Real.sqrt (((d:ℝ)/n)*(1-(d:ℝ)/n))
          let err (y : ℕ) := C*(x+1+bridgeEdgeLog M r y)
          let E₀ := sectionTypedGaussian type discard D (fun τ => ((d-j τ:ℕ):ℝ)/M) σ err
          let b := (if B = 0 then 0 else Real.exp (-(B:ℝ)/7))+
            C*Real.exp (-x)+4096*(B:ℝ)^2/d
          IsProbabilityMeasure μ ∧
          μ.map (fun z => z.2.1) = Measure.uniformOfFinset A ∧
          μ.map (fun z => (z.1,z.2.2)) = Q ∧
          μ {z | type z.2.1.toLeft ≠ z.1} = 0 ∧
          μ.real {z | ∃ y ≤ M, err y <
            |centeredPrefix z.2.1.toRight (((d-j z.1:ℕ):ℝ)/M) y -
              σ*⟪prefixVec M y,z.2.2⟫|} ≤ b ∧
          μ.real {z | z.2.1 ∈ D ∧ z.2.2 ∉ E₀ z.1} ≤
            b+(if B = 0 then 0 else Real.exp (-(B:ℝ)/7)) ∧
          (Measure.uniformOfFinset A).real D ≤ Q.real {z | z.2 ∈ E₀ z.1}+
            b+(if B = 0 then 0 else Real.exp (-(B:ℝ)/7)) := by
  classical
  obtain ⟨C,hC,hBridge⟩ := section_full_bridge
  refine ⟨C,hC,?_⟩
  intro n d r B hr hn hd hdn hBd hEnds hp₀ hp₁ x hx T _ _ _ _ type j discard hType hDiscard M A D
  obtain ⟨hA,μ,hμP,hμU,hμQ,hAgree,hErr⟩ :=
    hBridge n d r B hr hn hd hdn hBd hEnds hp₀ hp₁ x hx type j discard hType
  refine ⟨hA,μ,?_⟩
  intro π Q σ err E₀ b
  letI : IsProbabilityMeasure μ := hμP
  let rows (z : T × Finset (Fin (2*B*r) ⊕ Fin M) × Vec M) := z.2.1
  let typed (z : T × Finset (Fin (2*B*r) ⊕ Fin M) × Vec M) := (z.1,z.2.2)
  let a (τ : T) : ℝ := ((d-j τ:ℕ):ℝ)/M
  let bad := {z : T × Finset (Fin (2*B*r) ⊕ Fin M) × Vec M | ∃ y ≤ M,
    err y < |centeredPrefix z.2.1.toRight (a z.1) y - σ*⟪prefixVec M y,z.2.2⟫|}
  let U := {z : T × Finset (Fin (2*B*r) ⊕ Fin M) × Vec M | type z.2.1.toLeft ≠ z.1}
  let V := {z : T × Finset (Fin (2*B*r) ⊕ Fin M) × Vec M | z.1 ∈ discard}
  let W := {z : T × Finset (Fin (2*B*r) ⊕ Fin M) × Vec M | z.2.1 ∈ D ∧ z.2.2 ∉ E₀ z.1}
  let E : Set (T × Vec M) := {z | z.2 ∈ E₀ z.1}
  let pStar := if B = 0 then 0 else Real.exp (-(B:ℝ)/7)
  have hM : 2*B*r+M = n := by
    dsimp [M]
    have hE : 2*B*r ≤ n :=
      (Nat.mul_le_mul_right r (Nat.mul_le_mul_right B (by decide : 2 ≤ 4))).trans hEnds
    exact Nat.add_sub_of_le hE
  have hStar : π.toMeasure.real discard ≤ pStar :=
    section_type_discard_mass B r M d (by omega) (by rwa [hM]) (by rwa [hM]) type discard hDiscard hA
  have hV : μ.real V = π.toMeasure.real discard := by
    have hD : MeasurableSet (↑discard : Set T) := MeasurableSet.of_discrete
    have hq := map_measureReal_apply (μ := μ) (f := typed) (by fun_prop)
      (hD.prod MeasurableSet.univ : MeasurableSet ((↑discard : Set T) ×ˢ (Set.univ : Set (Vec M))))
    rw [show μ.map typed = Q from hμQ] at hq
    change Q.real ((↑discard : Set T) ×ˢ Set.univ) = _ at hq
    rw [measureReal_def,Measure.prod_prod,measure_univ,mul_one] at hq
    have ht : typed ⁻¹' ((↑discard : Set T) ×ˢ Set.univ) = V := by ext z; simp [typed,V]
    rw [ht] at hq
    exact hq.symm
  have hSub : W ⊆ U ∪ (V ∪ bad) := by
    intro z hz
    by_cases hu : z ∈ U
    · exact Or.inl hu
    by_cases hv : z ∈ V
    · exact Or.inr (Or.inl hv)
    right
    right
    by_contra hb
    have hAgree' : type z.2.1.toLeft = z.1 := by simpa only [U,Set.mem_ofPred_eq,not_not] using hu
    have hRet : z.1 ∉ discard := hv
    have hE : z.2.2 ∈ E₀ z.1 := by
      change z.2.2 ∈ sectionTypedGaussian type discard D a σ err z.1
      rw [sectionTypedGaussian,if_neg hRet]
      refine ⟨z.2.1.toRight,mem_image.mpr ⟨z.2.1,mem_filter.mpr ⟨hz.1,hAgree'⟩,rfl⟩,?_⟩
      intro y hy
      have h := le_of_not_gt (fun hlt => hb ⟨y,hy,hlt⟩)
      exact (by linarith only [(abs_le.mp h).1])
    exact hz.2 hE
  have hB : μ.real bad ≤ b := by
    change μ.real bad ≤ _ at hErr
    change μ.real bad ≤ pStar+C*Real.exp (-x)+4096*(B:ℝ)^2/d
    linarith only [hErr,hStar]
  have hW : μ.real W ≤ b+pStar := by
    have h₁ := (measureReal_mono (μ := μ) hSub).trans (measureReal_union_le _ _)
    have h₂ := measureReal_union_le (μ := μ) V bad
    have hU : μ.real U = 0 := by
      change μ U = 0 at hAgree
      rw [measureReal_def,hAgree,ENNReal.toReal_zero]
    rw [hU,zero_add] at h₁
    linarith only [h₁,h₂,hB,hV,hStar]
  refine ⟨hμP,hμU,hμQ,hAgree,hB,hW,?_⟩
  have hE : MeasurableSet E := by
    have hS : E = ⋃ τ, ({τ} : Set T) ×ˢ E₀ τ := by ext z; simp [E]
    rw [hS]
    exact MeasurableSet.iUnion fun τ => (measurableSet_singleton _).prod
      (sectionTypedGaussian_isClosed _ _ _ _ _ _ _).measurableSet
  have hRow : (Measure.uniformOfFinset A).real D = μ.real (rows ⁻¹' ↑D) := by
    rw [← show μ.map rows = _ from hμU,map_measureReal_apply (by fun_prop) MeasurableSet.of_discrete]
  have hTest : Q.real E = μ.real (typed ⁻¹' E) := by
    rw [← show μ.map typed = Q from hμQ,map_measureReal_apply (by fun_prop) hE]
  have hSub' : rows ⁻¹' ↑D ⊆ (typed ⁻¹' E) ∪ W := by
    intro z hz
    by_cases h : z.2.2 ∈ E₀ z.1
    · exact Or.inl h
    · exact Or.inr ⟨hz,h⟩
  have h := (measureReal_mono (μ := μ) hSub').trans (measureReal_union_le _ _)
  change (Measure.uniformOfFinset A).real D ≤ Q.real E + b + pStar
  rw [hRow,hTest]
  linarith only [h,hW]

end Diffuse
