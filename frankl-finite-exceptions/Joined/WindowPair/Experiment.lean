module

public import Joined.WindowMerge.ResetMergeLaw
public import Joined.WindowPair.Cut

@[expose] public section

namespace WindowPair

open MeasureTheory Finset WindowMerge
open scoped BigOperators Topology

/-- Every set of labels is an atom. -/
abbrev finsetMeasurable (Λ : Type*) : MeasurableSpace (Finset Λ) := ⊤
attribute [local instance] finsetMeasurable

instance finsetSingletons (Λ : Type*) : @MeasurableSingletonClass (Finset Λ) ⊤ :=
  ⟨fun _ => trivial⟩

section Positions
variable (d k : ℕ)

/-- The positions of the rows `A`, `B` and of the other labels. -/
abbrev PPos := MergePositions d (Fin 0) (Fin 0) (Fin k)

def rowA : Finset (PPos d k) := univ.map ⟨Sum.inl,Sum.inl_injective⟩
def rowB : Finset (PPos d k) :=
  univ.map ⟨fun i => Sum.inr (Sum.inl i),Sum.inr_injective.comp Sum.inl_injective⟩

variable {d k} {J : Finset (Fin d)}
def aPos (i : J) : PPos d k := Sum.inl (Sum.inl i.1)
def bPos (i : J) : PPos d k := Sum.inr (Sum.inl (Sum.inl i.1))
def oPos (i : J) : PPos d k := Sum.inr (Sum.inr (Sum.inl i.1))

theorem pairPos : PairPos (rowA d k) (rowB d k) (aPos (J := J)) bPos oPos where
  inja i j h := Subtype.ext (by simpa [aPos] using h)
  injb i j h := Subtype.ext (by simpa [bPos] using h)
  injo i j h := Subtype.ext (by simpa [oPos] using h)
  ha i := by simp [rowA,aPos]
  hb i := by simp [rowB,bPos]
  hoA i := by simp [rowA,oPos]
  hoB i := by simp [rowB,oPos]
  disj := disjoint_left.mpr fun p hp hq => by
    obtain ⟨i,-,rfl⟩ := mem_map.mp hp
    obtain ⟨j,-,hj⟩ := mem_map.mp hq
    simp at hj

theorem card_rowA : (rowA d k).card = d := by simp [rowA]
theorem card_rowB : (rowB d k).card = d := by simp [rowB]
theorem card_PPos : Fintype.card (PPos d k) = 3*d+k := by simp; omega
end Positions

section Paths
variable {P Λ ι : Type*} [Fintype P] [DecidableEq P] [Fintype Λ] [DecidableEq Λ]
  [Fintype ι] [DecidableEq ι]

/-- The middle row after the slots `m.1` have fired towards `A` and `m.2` towards the rest. -/
noncomputable def midOf (B : Finset P) (a b o : ι → P) (e : P ≃ Λ) (m : Finset ι × Finset ι) :
    Finset Λ :=
  ((B.map e.toEmbedding \ m.1.image fun i => e (b i)) \ m.2.image fun i => e (b i)) ∪
    ((m.1.image fun i => e (a i)) ∪ m.2.image fun i => e (o i))

/-- The middle row, with the first marks read at `s` and the second at `z`. -/
noncomputable def pathMid (B : Finset P) (a b o : ι → P) (e : P ≃ Λ)
    (x : ι → (ℝ × ℝ) × (ℝ × ℝ)) (s z : ℝ) : Finset Λ :=
  midOf B a b o e (movedSlots (fun i => (x i).1) s,movedSlots (fun i => (x i).2) z)

theorem pathAt_left (S : Finset P) (p q : ι → P) (e : P ≃ Λ) (x : ι → ℝ × ℝ) :
    LeftCont fun s => pathAt S p q e x s := fun s => by
  filter_upwards [movedSlots_left x s] with t ht
  simp only [pathAt,ht]

theorem pathMid_left (B : Finset P) (a b o : ι → P) (e : P ≃ Λ)
    (x : ι → (ℝ × ℝ) × (ℝ × ℝ)) (s : ℝ) :
    LeftCont fun t => pathMid B a b o e x s (s+t) := fun t => by
  have h : Filter.Tendsto (fun r => s+r) (𝓝[≤] t) (𝓝[≤] (s+t)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · exact ((continuous_const.add continuous_id).tendsto t).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact add_le_add_right hr s
  filter_upwards [h.eventually (movedSlots_left (fun i => (x i).2) (s+t))] with r hr
  simp only [pathMid,hr]

theorem pathAt_measurable {Ω : Type*} [MeasurableSpace Ω] (S : Finset P) (p q : ι → P)
    (e : P ≃ Λ) {x : Ω → ι → ℝ × ℝ} {s : Ω → ℝ} (hx : Measurable x) (hs : Measurable s) :
    Measurable fun ω => pathAt S p q e (x ω) (s ω) :=
  (measurable_of_finite fun m : Finset ι => (S.map e.toEmbedding \ m.image fun i => e (p i)) ∪
    m.image fun i => e (q i)).comp (movedSlots_measurable hx hs)

theorem pathMid_measurable {Ω : Type*} [MeasurableSpace Ω] (B : Finset P) (a b o : ι → P)
    (e : P ≃ Λ) {x : Ω → ι → (ℝ × ℝ) × (ℝ × ℝ)} {s z : Ω → ℝ} (hx : Measurable x)
    (hs : Measurable s) (hz : Measurable z) :
    Measurable fun ω => pathMid B a b o e (x ω) (s ω) (z ω) := by
  have h₁ : Measurable fun ω => fun i => (x ω i).1 := Measurable.of_eval fun i =>
    measurable_fst.comp ((measurable_pi_apply i).comp hx)
  have h₂ : Measurable fun ω => fun i => (x ω i).2 := Measurable.of_eval fun i =>
    measurable_snd.comp ((measurable_pi_apply i).comp hx)
  exact (measurable_of_finite (midOf B a b o e)).comp
    ((movedSlots_measurable h₁ hs).prodMk (movedSlots_measurable h₂ hz))
end Paths

section Trial
variable {d k N : ℕ} {l : ℝ}

/-- The count, the order at time zero and the marks. -/
abbrev PState (d k N : ℕ) (l : ℝ) := ContinuousMergeState d N (Fin 0) (Fin 0) (Fin k) l

/-- A trial: the coupled path and the private variables of `A` and `B`. -/
abbrev Trial (d k N : ℕ) (l : ℝ) := PState d k N l × (ℝ × ℝ)

noncomputable def stateA (x : PState d k N l) (s : ℝ) : Finset (Fin N) :=
  pathAt (rowA d k) aPos bPos x.1.2 (fun i => (x.2 i).1) s

noncomputable def stateB (x : PState d k N l) (s z : ℝ) : Finset (Fin N) :=
  pathMid (rowB d k) aPos bPos oPos x.1.2 x.2 s z

/-- The union of the two rows at the external time `z`. -/
noncomputable def stateU (x : PState d k N l) (z : ℝ) : Finset (Fin N) :=
  pathAt (rowA d k ∪ rowB d k) bPos oPos x.1.2 (fun i => (x.2 i).2) z

/-- The cutoff of `A`. -/
noncomputable def cutA (R : ℝ) (f : Finset (Fin N) → ℝ) (ω : Trial d k N l) : ℝ :=
  cutoff R f ω.2.1 (stateA ω.1)

/-- `Q^s`, the cutoff of `B` started at `s`. -/
noncomputable def cutB (R : ℝ) (f : Finset (Fin N) → ℝ) (ω : Trial d k N l) (s : ℝ) : ℝ :=
  cutoff R f ω.2.2 fun t => stateB ω.1 s (s+t)

noncomputable def setScore (v : Fin N → ℝ) (X : Finset (Fin N)) : ℝ := ∑ x ∈ X, v x

/-- `S = T+Q^T`. -/
noncomputable def trialSum (R : ℝ) (f : Finset (Fin N) → ℝ) (ω : Trial d k N l) : ℝ :=
  cutA R f ω+cutB R f ω (cutA R f ω)

/-- `Z = T-V(A)`. -/
noncomputable def trialZ (R : ℝ) (f : Finset (Fin N) → ℝ) (v : Fin N → ℝ)
    (ω : Trial d k N l) : ℝ := cutA R f ω-setScore v (stateA ω.1 0)

/-- `Z^s = Q^s-V_B^s`; `Z' = Z^0`. -/
noncomputable def trialZB (R : ℝ) (f : Finset (Fin N) → ℝ) (v : Fin N → ℝ)
    (ω : Trial d k N l) (s : ℝ) : ℝ := cutB R f ω s-setScore v (stateB ω.1 s s)

/-- The values of the data `𝒰`: the count and the union path on `[-2R,2R]`. -/
abbrev UData (N : ℕ) (l R : ℝ) :=
  Fin (⌊l+l⌋₊+1) × (Set.Icc (-(2*R)) (2*R) → Finset (Fin N))

noncomputable def trialU (R : ℝ) (ω : Trial d k N l) : UData N l R :=
  (ω.1.1.1,fun z => stateU ω.1 z)

/-- `V(U)` at time zero as a function of `𝒰`. -/
noncomputable def scoreU {R : ℝ} (hR : 0 ≤ R) (v : Fin N → ℝ) (y : UData N l R) : ℝ :=
  setScore v (y.2 ⟨0,by constructor <;> linarith⟩)

/-- The private variables. -/
noncomputable def coinLaw : Measure ℝ := volume.restrict (Set.Ioc 0 1)

instance : IsProbabilityMeasure coinLaw := ⟨by simp [coinLaw]⟩

/-- The law of a trial. -/
noncomputable def trialLaw (d k : ℕ) (v : Fin N → ℝ) (κ l u : ℝ) : Measure (Trial d k N l) :=
  (continuousResetMergeLaw v κ l u).prod (coinLaw.prod coinLaw)

theorem state_measurable {β : Type*} [MeasurableSpace β] {F : PState d k N l → β}
    (h : ∀ r, Measurable fun x => F ⟨r,x⟩) : Measurable F := (measurable_sigma_path_iff _).2 h

theorem sigma_prod_measurable {ι β γ : Type*} [Countable ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] [MeasurableSpace β] [MeasurableSpace γ]
    {F : (Σ i, X i) × β → γ} (h : ∀ i, Measurable fun z : X i × β => F (⟨i,z.1⟩,z.2)) :
    Measurable F := by
  intro S hS
  have he (i : ι) : MeasurableEmbedding (Sigma.mk i : X i → Σ i, X i) := by
    refine ⟨sigma_mk_injective,measurable_sigma_mk_path i,fun T hT => ?_⟩
    refine MeasurableSpace.measurableSet_iInf.mpr fun j => ?_
    change MeasurableSet (Sigma.mk j ⁻¹' (Sigma.mk i '' T))
    by_cases hij : i = j
    · subst hij; rwa [Set.preimage_image_eq _ sigma_mk_injective]
    · convert MeasurableSet.empty
      ext x
      simp only [Set.mem_preimage,Set.mem_image,Set.mem_empty_iff_false,iff_false]
      rintro ⟨y,-,hy⟩; exact hij (congrArg Sigma.fst hy)
  have h₁ : F ⁻¹' S = ⋃ i, Prod.map (Sigma.mk i) id '' ((fun z : X i × β => F (⟨i,z.1⟩,z.2)) ⁻¹' S) := by
    ext ⟨⟨i,x⟩,b⟩
    simp only [Set.mem_preimage,Set.mem_iUnion,Set.mem_image]
    constructor
    · intro hx; exact ⟨i,(x,b),hx,rfl⟩
    · rintro ⟨j,⟨y,c⟩,hy,he⟩; rw [← he]; exact hy
  rw [h₁]
  exact MeasurableSet.iUnion fun i =>
    ((he i).prodMap MeasurableEmbedding.id).measurableSet_image.mpr (h i hS)

end Trial
end WindowPair
