module

public import Joined.CorrectionEnergy
public import Joined.Projection
public import Joined.SectionCoverage

@[expose] public section

/-! The shifted, enlarged typed family from the paper's common setting
for §§6 and 7. -/

open Set Filter MeasureTheory ProbabilityTheory Finset
open scoped Topology RealInnerProductSpace
noncomputable section

namespace Diffuse

def sectionEdgeError (M r S : ℕ) (C : ℝ) (y : ℕ) : ℝ :=
  C*(Real.log (((2:ℕ):ℝ)+(S:ℝ))+1+bridgeEdgeLog M r y)

def sectionLogShift (M : ℕ) (σ C L₀ : ℝ) : Vec M :=
  correctionVec M σ (fun y => C*Real.log (1+(min y (M-y):ℕ)/L₀))

def sectionEndBall (M L : ℕ) : Set (Vec M) :=
  {w | w ∈ endPrefixSpan M L ∧ ‖w‖ ≤ 1}

theorem sectionEndBall_isCompact (M L : ℕ) : IsCompact (sectionEndBall M L) := by
  have he : sectionEndBall M L = (endPrefixSpan M L : Set (Vec M)) ∩ Metric.closedBall 0 1 := by
    ext x
    simp [sectionEndBall,Metric.mem_closedBall,dist_zero_right]
  rw [he,Set.inter_comm]
  exact (isCompact_closedBall 0 1).inter_right (endPrefixSpan M L).closed_of_finiteDimensional

def sectionTypedCarrier {T : Type*} {M : ℕ} (E₀ : T → Set (Vec M))
    (h : Vec M) (L : ℕ) : Set (T × Vec M) :=
  {p | p.2 ∈ enlargedSection (E₀ p.1) h (sectionEndBall M L)}

theorem sectionTypedSet_measurable {T : Type*} [Fintype T] [MeasurableSpace T]
    [DiscreteMeasurableSpace T] {M : ℕ} (E : T → Set (Vec M)) (hE : ∀ τ, MeasurableSet (E τ)) :
    MeasurableSet {x : T × Vec M | x.2 ∈ E x.1} := by
  have he : {x : T × Vec M | x.2 ∈ E x.1} = ⋃ τ, ({τ} : Set T) ×ˢ E τ := by
    ext x
    simp
  rw [he]
  exact MeasurableSet.iUnion fun τ => (measurableSet_singleton _).prod (hE _)

theorem sectionTypedCarrier_measurable {T : Type*} [Fintype T] [MeasurableSpace T]
    [DiscreteMeasurableSpace T] {M : ℕ} (E₀ : T → Set (Vec M))
    (h₀ : ∀ τ, IsClosed (E₀ τ)) (h : Vec M) (L : ℕ) :
    MeasurableSet (sectionTypedCarrier E₀ h L) :=
  sectionTypedSet_measurable _ (fun τ => (enlargedSection_isClosed (E₀ τ) _ h (h₀ τ)
    (sectionEndBall_isCompact M L)).measurableSet)

theorem sectionTypedCarrier_add_ball {T : Type*} {M : ℕ} (E₀ : T → Set (Vec M))
    (h : Vec M) (L : ℕ) (w : Vec M) (hw : w ∈ endPrefixSpan M L) (hw₁ : ‖w‖ ≤ 1) :
    ∀ p : T × Vec M, p.2+h ∈ E₀ p.1 → (p.1,p.2+w) ∈ sectionTypedCarrier E₀ h L := by
  intro p hp
  exact ⟨p.2+h,hp,w,⟨hw,hw₁⟩,by rw [add_sub_cancel_right]⟩

theorem sectionTypedGaussian_add {T L : Type*} [DecidableEq T] [DecidableEq L] {M : ℕ}
    (type : Finset L → T) (discard : Finset T) (D : Finset (Finset (L ⊕ Fin M)))
    (a : T → ℝ) (σ : ℝ) (e : ℕ → ℝ) (hσ : 0 ≤ σ) (v : Vec M)
    (hv : ∀ y ≤ M, ⟪prefixVec M y,v⟫ ≤ 0) (τ : T) :
    ∀ x ∈ sectionTypedGaussian type discard D a σ e τ,
      x+v ∈ sectionTypedGaussian type discard D a σ e τ := by
  unfold sectionTypedGaussian
  split
  · exact fun x hx => (Set.notMem_empty x hx).elim
  · exact gaussianSection_add _ _ _ _ v hσ hv

theorem sectionTypedCarrier_add {T L : Type*} [DecidableEq T] [DecidableEq L] {M : ℕ}
    (type : Finset L → T) (discard : Finset T) (D : Finset (Finset (L ⊕ Fin M)))
    (a : T → ℝ) (σ : ℝ) (e : ℕ → ℝ) (hσ : 0 ≤ σ) (v h : Vec M) (K : ℕ)
    (hv : ∀ y ≤ M, ⟪prefixVec M y,v⟫ ≤ 0) :
    let E := sectionTypedCarrier (sectionTypedGaussian type discard D a σ e) h K
    ∀ p ∈ E, (p.1,p.2+v) ∈ E := by
  intro E p hp
  obtain ⟨g,hg,w,hw,he⟩ := hp
  refine ⟨g+v,sectionTypedGaussian_add type discard D a σ e hσ v hv p.1 g hg,w,hw,?_⟩
  change p.2+v = g+v-h+w
  rw [he]
  abel

theorem sectionTypedCarrier_witness {T L : Type*} [DecidableEq T] [DecidableEq L] {M : ℕ}
    (type : Finset L → T) (discard : Finset T) (D : Finset (Finset (L ⊕ Fin M)))
    (a : T → ℝ) (r S : ℕ) (σ C L₀ : ℝ) (hM : 0 < M) (hr : 0 < r)
    (hσ : 0 < σ) (hSigmaSq : σ^2 ≤ 2/(r:ℝ)) (hC : 0 ≤ C) (hL : 0 < L₀) :
    let h := sectionLogShift M σ C L₀
    let e := sectionEdgeError M r S C
    let E := sectionTypedCarrier (sectionTypedGaussian type discard D a σ e) h (r*S)
    let H := C*(Real.log (2+(S:ℝ))+1+Real.log (2+L₀/r))+2*Real.sqrt S
    ∀ p ∈ E, ∃ X ∈ D, type X.toLeft = p.1 ∧
      ∀ y ≤ M, σ*⟪prefixVec M y,p.2⟫-H ≤ centeredPrefix X.toRight (a p.1) y := by
  intro h e E H p hp
  let F := (D.filter fun X => type X.toLeft = p.1).image Finset.toRight
  have hE : p.2 ∈ enlargedSection (gaussianSection F (a p.1) σ e) h (sectionEndBall M (r*S)) := by
    obtain ⟨g,hg,w,hw,he⟩ := hp
    refine ⟨g,?_,w,hw,he⟩
    unfold sectionTypedGaussian at hg
    split at hg
    · exact (Set.notMem_empty _ hg).elim
    · exact hg
  obtain ⟨Y,hY,hPrefix⟩ := gaussianSection_log_budget (S := S) F (a p.1) σ C
    (Real.log (2+(S:ℝ))) L₀ hM hr hσ hSigmaSq hC hL p.2 hE
  obtain ⟨X,hX,hYx⟩ := mem_image.mp hY
  refine ⟨X,(mem_filter.mp hX).1,(mem_filter.mp hX).2,?_⟩
  simpa only [hYx] using hPrefix

end Diffuse
