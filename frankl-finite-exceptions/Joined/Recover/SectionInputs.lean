module

public import Joined.Recover.SectionData

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Diffuse
open scoped ENNReal Topology

namespace Window.Recover

noncomputable section

def SectionSpec.shiftedCarrier₀ {s : Sequence} (σ : SectionSpec s) (i : ℕ)
    (τ : EndType (σ.B i)) : Set (Vec (σ.middle i)) :=
  {g | g+σ.translation i ∈ σ.carrier₀ i τ}

def SectionSpec.couplingError {s : Sequence} (σ : SectionSpec s) (i : ℕ)
    (ν : Measure (Row (s.params i).n × Vec (σ.middle i))) : ℝ :=
  ν.real {x | x.1 ∈ s.family i ∧
    x.2 ∉ σ.carrier₀ i (rowEndType (s.params i).r (σ.B i) x.1)}

def SectionSpec.coupled {s : Sequence} (σ : SectionSpec s) (i : ℕ)
    (ν : Measure (Row (s.params i).n × Vec (σ.middle i))) : Prop :=
  ν.map Prod.fst = sliceMeasure (s.params i) ∧
    ν.map (fun x => (rowEndType (s.params i).r (σ.B i) x.1,x.2)) =
      (endTypeLaw (s.params i) (σ.B i)).prod (stdGaussian (Vec (σ.middle i)))

/-- Lemma 6.1 in the setting of (6.1), including the coupled carrier
bound and both translation properties. -/
def SectionLemmaAt (C₀ : ℝ) : Prop :=
  ∀ (s : Sequence), s.Base → ∀ σ : SectionSpec s, σ.C₀ = C₀ → σ.scale →
    (∃ C : ℝ, 0 < C ∧ ∀ᶠ i in atTop,
      (∑ j : Fin (σ.middle i), (σ.translation i) j) = 0 ∧
      (∀ y ≤ σ.middle i, σ.noiseScale i * inner ℝ (prefixVec (σ.middle i) y)
        (σ.translation i) = σ.f i y) ∧
      ‖σ.translation i‖^2 ≤ C*(s.params i).r/σ.L₀ i) ∧
    Tendsto (fun i => ‖σ.translation i‖) atTop (𝓝 0) ∧
    (∀ᶠ i in atTop, ∀ τ g, g ∈ σ.carrier i τ →
      ∃ X ∈ s.family i, rowEndType (s.params i).r (σ.B i) X = τ ∧
        ∀ j ≤ σ.middle i, σ.noiseScale i * inner ℝ (prefixVec (σ.middle i) j) g - σ.H₀ i ≤
          (σ.midCount i j X : ℝ)-σ.midRate i τ*j) ∧
    (σ.largeOrZero →
      (∃ ν : ∀ i, Measure (Row (s.params i).n × Vec (σ.middle i)),
        (∀ i, σ.coupled i (ν i)) ∧
        Tendsto (fun i => σ.couplingError i (ν i)) atTop (𝓝 0)) ∧
      ∃ e₁ e₂ : ℕ → ℝ, Tendsto e₁ atTop (𝓝 0) ∧ Tendsto e₂ atTop (𝓝 0) ∧
        ∀ᶠ i in atTop,
          sliceFamilyMass (s.params i) (s.family i) ≤ σ.mass i (σ.carrier₀ i)+e₁ i ∧
          σ.mass i (σ.carrier₀ i) ≤ σ.mass i (σ.shiftedCarrier₀ i)+e₂ i ∧
          ∀ τ, σ.shiftedCarrier₀ i τ ⊆ σ.carrier i τ) ∧
    (∀ i τ (w : Vec (σ.middle i)), (∀ j ≤ σ.middle i, inner ℝ (prefixVec (σ.middle i) j) w ≤ 0) →
      (∀ g ∈ σ.carrier₀ i τ, g+w ∈ σ.carrier₀ i τ) ∧
      (∀ g ∈ σ.carrier i τ, g+w ∈ σ.carrier i τ))

def SectionLemma : Prop := ∃ C₀ : ℝ, 0 < C₀ ∧ SectionLemmaAt C₀

def SectionSpec.endScore {s : Sequence} (σ : SectionSpec s) (i : ℕ)
    (marks : EndCell (σ.B i) → ℝ) (τ : EndType (σ.B i)) : ℝ :=
  τ.elim 0 fun z => ∑ c, marks c*((z c).val -
    (endCut (s.params i).r (σ.B i) (c.2.val+1)-endCut (s.params i).r (σ.B i) c.2.val : ℕ) /
      ((s.params i).r : ℝ))

def SectionSpec.testVariance {s : Sequence} (σ : SectionSpec s) (i : ℕ)
    (marks : EndCell (σ.B i) → ℝ) (v : Vec (σ.middle i)) : ℝ :=
  (∑ c, ((endCut (s.params i).r (σ.B i) (c.2.val+1) -
    endCut (s.params i).r (σ.B i) c.2.val : ℕ)/((s.params i).r : ℝ))*marks c^2)+‖v‖^2

def SectionSpec.poissonClose {s : Sequence} (σ : SectionSpec s) : Prop :=
  Tendsto (fun i => ∑ τ, |(endTypeLaw (s.params i) (σ.B i)).real {τ} -
    (endPoissonLaw (s.params i).r (σ.B i)).real {τ}|) atTop (𝓝 0)

/-- Proposition 6.2 as a transfer for the scores in (6.2). -/
def SectionTransfer : Prop :=
  ∀ (s : Sequence), s.Base → ∀ σ : SectionSpec s, σ.scale → σ.largeOrZero →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, 1/2-ε ≤ sliceFamilyMass (s.params i) (s.family i)) →
    ∀ (marks : ∀ i, EndCell (σ.B i) → ℝ) (v : ∀ i, Vec (σ.middle i)),
      (∀ i c, |marks i c| ≤ 1) →
      (let P i := Real.sqrt (σ.testVariance i (marks i) (v i))
       ((∀ i, σ.B i = 0) → ∀ i, P i = 1) →
       (Tendsto σ.B atTop atTop → Tendsto P atTop atTop ∧ σ.poissonClose) →
       ∀ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) →
       Tendsto (fun i => σ.mass i (fun τ => σ.carrier i τ ∩
         {g | ε i < (σ.endScore i (marks i) τ+inner ℝ (v i) g)/P i})) atTop (𝓝 0) →
       s.Diffuse ∧ Tendsto (fun i => sliceFamilyMass (s.params i) (s.family i)) atTop (𝓝 (1/2)))

def SectionTransferAt (C₀ : ℝ) : Prop :=
  ∀ (s : Sequence), s.Base → ∀ σ : SectionSpec s, σ.C₀ = C₀ → σ.scale → σ.largeOrZero →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, 1/2-ε ≤ sliceFamilyMass (s.params i) (s.family i)) →
    ∀ (marks : ∀ i, EndCell (σ.B i) → ℝ) (v : ∀ i, Vec (σ.middle i)),
      (∀ i c, |marks i c| ≤ 1) →
      (let P i := Real.sqrt (σ.testVariance i (marks i) (v i))
       ((∀ i, σ.B i = 0) → ∀ i, P i = 1) →
       (Tendsto σ.B atTop atTop → Tendsto P atTop atTop ∧ σ.poissonClose) →
       ∀ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) →
       Tendsto (fun i => σ.mass i (fun τ => σ.carrier i τ ∩
         {g | ε i < (σ.endScore i (marks i) τ+inner ℝ (v i) g)/P i})) atTop (𝓝 0) →
       s.Diffuse ∧ Tendsto (fun i => sliceFamilyMass (s.params i) (s.family i)) atTop (𝓝 (1/2)))


end

end Window.Recover
