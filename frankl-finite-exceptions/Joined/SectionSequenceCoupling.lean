module

public import Joined.SectionReturnToSlice
public import Joined.SectionSequenceBounds
public import Joined.SectionTestSequence

@[expose] public section

/-! Select the typed bridge simultaneously along the sequence. -/

open Set Filter MeasureTheory ProbabilityTheory Finset Window
open scoped Topology ENNReal RealInnerProductSpace
noncomputable section

namespace Diffuse

def sectionSplitFamily (a : Parameters) (B : ℕ) (D : Family a.n) :
    Finset (Finset (Fin (2*B*a.r) ⊕ Fin (a.n-2*B*a.r))) :=
  if h : 2*B*a.r ≤ a.n then
    D.image (fun X => X.map (sectionLayout h).symm.toEmbedding) else ∅

abbrev SectionRowSpace (a : Parameters) (B : ℕ) :=
  Finset (Fin (2*B*a.r) ⊕ Fin (a.n-2*B*a.r))

def sectionUniformSet (a : Parameters) (B : ℕ) : Finset (SectionRowSpace a B) :=
  (Finset.univ : SectionRowSpace a B).powersetCard a.d

theorem sectionUniformSet_nonempty (a : Parameters) (h : a.d ≤ a.n) (B : ℕ) :
    (sectionUniformSet a B).Nonempty := by
  apply powersetCard_nonempty.mpr
  simp only [card_univ,Fintype.card_sum,Fintype.card_fin]
  by_cases hE : 2*B*a.r ≤ a.n
  · rwa [Nat.add_sub_of_le hE]
  · exact h.trans (by omega)

def sectionCanonicalCell (a : Parameters) (h : 0 < a.r) (B : ℕ) :
    Fin (2*B*a.r) → SectionCells B :=
  sectionLabelCell h (sectionEndEquiv B a.r)

def sectionCanonicalType (a : Parameters) (h : 0 < a.r) (B : ℕ) :
    Finset (Fin (2*B*a.r)) → SectionCellType B a.r :=
  sectionRowType (sectionCanonicalCell a h B)

def sectionTypeLaw (a : Parameters) (h : 0 < a.r) (hd : a.d ≤ a.n) (B : ℕ) :
    PMF (SectionCellType B a.r) :=
  sectionFiberPMF (sectionUniformSet a B) (sectionUniformSet_nonempty a hd B)
    (fun X => sectionCanonicalType a h B X.toLeft)

abbrev SectionJointSpace (a : Parameters) (B : ℕ) :=
  SectionCellType B a.r × SectionRowSpace a B × Vec (a.n-2*B*a.r)

def sectionCoverageConstant : ℝ := Classical.choose section_full_coverage

theorem sectionCoverageConstant_pos : 0 < sectionCoverageConstant :=
  (Classical.choose_spec section_full_coverage).1

set_option maxHeartbeats 1000000 in
theorem section_sequence_coupling (s : Sequence) (hs : s.Base) (B S : ℕ → ℕ)
    (hGeometry : ∀ᶠ i in atTop, let a := s.params i
      8 ≤ a.r ∧ 0 < a.n ∧ 0 < a.d ∧ a.d ≤ a.n ∧ 32*B i ≤ a.d ∧ 4*B i*a.r ≤ a.n ∧
      1/(a.r:ℝ) ≤ a.p ∧ a.p ≤ (3/2)/(a.r:ℝ) ∧ 1 ≤ Real.log (2+(S i:ℝ))) :
    let C := sectionCoverageConstant
    ∃ μ : ∀ i, Measure (SectionJointSpace (s.params i) (B i)),
      (∀ i, IsProbabilityMeasure (μ i)) ∧
      (∀ i, let a := s.params i
        let π := sectionTypeLaw a (lt_of_lt_of_le (by decide : (0:ℕ) < 3) (hs.1 i).1.1)
          ((Nat.le_add_left _ _).trans (hs.1 i).1.2.2) (B i)
        (μ i).map (fun z => (z.1,z.2.2)) =
          π.toMeasure.prod (stdGaussian (Vec (a.n-2*B i*a.r)))) ∧
      (∀ᶠ i in atTop, let a := s.params i
        let M := a.n-2*B i*a.r
        let type := sectionCanonicalType a (lt_of_lt_of_le (by decide : (0:ℕ) < 3) (hs.1 i).1.1) (B i)
        let D := sectionSplitFamily a (B i) (s.family i)
        let E₀ := sectionTypedGaussian type sectionDiscardTypes D
          (fun τ => ((a.d-sectionTypeSize τ:ℕ):ℝ)/M)
          (g4Sigma a) (sectionEdgeError M a.r (S i) C)
        let δ := if B i = 0 then 0 else Real.exp (-(B i:ℝ)/7)
        let b := δ+C*Real.exp (-Real.log (2+(S i:ℝ)))+4096*(B i:ℝ)^2/a.d
        let e := sectionEdgeError M a.r (S i) C
        (μ i).map (fun z => z.2.1) = Measure.uniformOfFinset (sectionUniformSet a (B i)) ∧
        (μ i) {z | type z.2.1.toLeft ≠ z.1} = 0 ∧
        (μ i).real {z | ∃ y ≤ M, e y <
          |centeredPrefix z.2.1.toRight (((a.d-sectionTypeSize z.1:ℕ):ℝ)/M) y -
            g4Sigma a*⟪prefixVec M y,z.2.2⟫|} ≤ b ∧
        (μ i).real {z | z.2.1 ∈ D ∧ z.2.2 ∉ E₀ z.1} ≤ b+δ) := by
  classical
  intro C
  have hBridge := (Classical.choose_spec section_full_coverage).2
  let a := s.params
  let M (i : ℕ) := (a i).n-2*B i*(a i).r
  let hr (i : ℕ) : 0 < (a i).r := lt_of_lt_of_le (by decide : (0:ℕ) < 3) (hs.1 i).1.1
  let hd (i : ℕ) : (a i).d ≤ (a i).n := (Nat.le_add_left _ _).trans (hs.1 i).1.2.2
  let π (i : ℕ) := sectionTypeLaw (a i) (hr i) (hd i) (B i)
  let Q (i : ℕ) := (π i).toMeasure.prod (stdGaussian (Vec (M i)))
  let type (i : ℕ) := sectionCanonicalType (a i) (hr i) (B i)
  let D (i : ℕ) := sectionSplitFamily (a i) (B i) (s.family i)
  let x (i : ℕ) := Real.log (2+(S i:ℝ))
  let E₀ (i : ℕ) := sectionTypedGaussian (type i) sectionDiscardTypes (D i)
    (fun τ => (((a i).d-sectionTypeSize τ:ℕ):ℝ)/M i)
    (g4Sigma (a i)) (sectionEdgeError (M i) (a i).r (S i) C)
  let δ (i : ℕ) := if B i = 0 then 0 else Real.exp (-(B i:ℝ)/7)
  let b (i : ℕ) := δ i+C*Real.exp (-x i)+4096*(B i:ℝ)^2/(a i).d
  let Good (i : ℕ) (μ : Measure (SectionJointSpace (a i) (B i))) : Prop :=
      μ.map (fun z => z.2.1) = Measure.uniformOfFinset (sectionUniformSet (a i) (B i)) ∧
      μ {z | type i z.2.1.toLeft ≠ z.1} = 0 ∧
      μ.real {z | ∃ y ≤ M i, sectionEdgeError (M i) (a i).r (S i) C y <
        |centeredPrefix z.2.1.toRight ((((a i).d-sectionTypeSize z.1:ℕ):ℝ)/M i) y -
          g4Sigma (a i)*⟪prefixVec (M i) y,z.2.2⟫|} ≤ b i ∧
      μ.real {z | z.2.1 ∈ D i ∧ z.2.2 ∉ E₀ i z.1} ≤ b i+δ i
  let R (i : ℕ) (μ : Measure (SectionJointSpace (a i) (B i))) : Prop :=
    IsProbabilityMeasure μ ∧ μ.map (fun z => (z.1,z.2.2)) = Q i
  have hGeom : ∀ᶠ i in atTop, ∃ μ, R i μ ∧ Good i μ := by
    filter_upwards [hGeometry] with i hi
    obtain ⟨hr',hn,hd',hdn,hBd,hEnd,hp₀,hp₁,hx⟩ := hi
    have h := hBridge (a i).n (a i).d (a i).r (B i) hr' hn hd' hdn hBd hEnd hp₀ hp₁
      (x i) hx (type i) sectionTypeSize sectionDiscardTypes
      (fun τ => sectionRowType_exact_size (sectionCanonicalCell (a i) (hr i) (B i)) τ)
      (sectionRowType_discard_iff _) (D i)
    obtain ⟨hA,μ,hμ,hU,hQ,hAgree,hErr,hCover,_⟩ := h
    exact ⟨μ,⟨hμ,hQ⟩,⟨hU,hAgree,hErr,hCover⟩⟩
  have hEverywhere (i : ℕ) : ∃ μ, R i μ := by
    let f (z : SectionCellType (B i) (a i).r × Vec (M i)) :
        SectionJointSpace (a i) (B i) := (z.1,∅,z.2)
    have hf : Measurable f := by unfold f; fun_prop
    refine ⟨(Q i).map f,((Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance),?_⟩
    rw [Measure.map_map (by fun_prop) hf]
    change (Q i).map id = Q i
    exact Measure.map_id
  have hChoose (i : ℕ) : ∃ μ, R i μ ∧ ((∃ ν, R i ν ∧ Good i ν) → Good i μ) := by
    by_cases h : ∃ ν, R i ν ∧ Good i ν
    · obtain ⟨μ,hr,hg⟩ := h
      exact ⟨μ,hr,fun _ => hg⟩
    · obtain ⟨μ,hr⟩ := hEverywhere i
      exact ⟨μ,hr,fun hn => (h hn).elim⟩
  choose μ hμ using hChoose
  exact ⟨μ,fun i => (hμ i).1.1,fun i => (hμ i).1.2,hGeom.mono (fun i hi => (hμ i).2 hi)⟩

end Diffuse
