module

public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Distributions.Uniform
public import Joined.Recover.PricePoissonInputs

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Diffuse
open scoped ENNReal Topology

namespace Window.Recover

noncomputable section

abbrev EndCell (B : ℕ) := Bool × Fin (B^2)
abbrev EndType (B : ℕ) := Option (EndCell B → Fin (4*B+1))
instance endTypeMeasurable (B : ℕ) : MeasurableSpace (EndType B) := ⊤

instance endTypeDiscrete (B : ℕ) : DiscreteMeasurableSpace (EndType B) := ⟨fun _ => trivial⟩

def endCut (r B j : ℕ) : ℕ := j*r/B

/-- An end label numbered outward from the nearest end, starting at zero. -/
def endLabel (n : ℕ) (right : Bool) (x : Fin n) : ℕ :=
  if right then n-1-x.val else x.val

def endCell {n : ℕ} (r B : ℕ) (c : EndCell B) : Row n :=
  univ.filter fun x =>
    endCut r B c.2.val ≤ endLabel n c.1 x ∧ endLabel n c.1 x < endCut r B (c.2.val+1)

def endCounts {n : ℕ} (r B : ℕ) (X : Row n) (c : EndCell B) : ℕ :=
  (X ∩ endCell r B c).card

def encodeEndCounts {B : ℕ} (z : EndCell B → ℕ) : EndType B :=
  if h : (∑ c, z c) ≤ 4*B then
    some (fun c => ⟨z c,(single_le_sum (fun i _ => Nat.zero_le (z i)) (mem_univ c)).trans_lt
      (Nat.lt_succ_of_le h)⟩)
  else none

def rowEndType {n : ℕ} (r B : ℕ) (X : Row n) : EndType B :=
  encodeEndCounts (endCounts r B X)

def sliceMeasure (a : Parameters) : Measure (Row a.n) :=
  Measure.uniformOfFinset (Window.slice a.n a.d)

def endTypeLaw (a : Parameters) (B : ℕ) : Measure (EndType B) :=
  (sliceMeasure a).map (rowEndType a.r B)

def endPoissonLaw (r B : ℕ) : Measure (EndType B) :=
  (Measure.pi fun c : EndCell B => poissonMeasure
    (⟨(endCut r B (c.2.val+1)-endCut r B c.2.val : ℕ)/(r : ℝ),
      div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)⟩)).map encodeEndCounts

def sliceFamilyMass (a : Parameters) (D : Family a.n) : ℝ :=
  (sliceMeasure a).real (D : Set (Row a.n))

structure SectionSpec (s : Sequence) where
  B : ℕ → ℕ
  S : ℕ → ℕ
  L₀ : ℕ → ℝ
  C₀ : ℝ
  C₀_pos : 0 < C₀

def SectionSpec.middle {s : Sequence} (σ : SectionSpec s) (i : ℕ) : ℕ :=
  (s.params i).n-2*σ.B i*(s.params i).r

def SectionSpec.scale {s : Sequence} (σ : SectionSpec s) : Prop :=
  Tendsto σ.S atTop atTop ∧
  (∀ i, ((s.params i).r : ℝ) ≤ σ.L₀ i) ∧
  Tendsto (fun i => σ.L₀ i/(s.params i).r) atTop atTop ∧
  Tendsto (fun i => ((s.params i).r : ℝ)*σ.S i/σ.middle i) atTop (𝓝 0) ∧
  Tendsto (fun i => (σ.B i : ℝ)^2/(s.params i).d+σ.B i*(s.params i).θ) atTop (𝓝 0)

def SectionSpec.x {s : Sequence} (σ : SectionSpec s) (i : ℕ) : ℝ :=
  Real.log (2+σ.S i)

def SectionSpec.e {s : Sequence} (σ : SectionSpec s) (i j : ℕ) : ℝ :=
  σ.C₀*(σ.x i+1+Real.log (2+(edgeDist (σ.middle i) j : ℝ)/(s.params i).r))

def SectionSpec.f {s : Sequence} (σ : SectionSpec s) (i j : ℕ) : ℝ :=
  σ.C₀*Real.log (1+(edgeDist (σ.middle i) j : ℝ)/σ.L₀ i)

def SectionSpec.noiseScale {s : Sequence} (_ : SectionSpec s) (i : ℕ) : ℝ :=
  Real.sqrt ((s.params i).p*(1-(s.params i).p))

def SectionSpec.translation {s : Sequence} (σ : SectionSpec s) (i : ℕ) : Vec (σ.middle i) :=
  WithLp.toLp 2 fun j => (σ.f i (j.val+1)-σ.f i j.val)/σ.noiseScale i

def SectionSpec.edgeBall {s : Sequence} (σ : SectionSpec s) (i : ℕ) :
    Set (Vec (σ.middle i)) :=
  (Submodule.span ℝ {v | ∃ j ≤ σ.middle i,
    edgeDist (σ.middle i) j ≤ (s.params i).r*σ.S i ∧ v = prefixVec (σ.middle i) j} :
    Set (Vec (σ.middle i))) ∩ Metric.closedBall 0 1

def SectionSpec.H₀ {s : Sequence} (σ : SectionSpec s) (i : ℕ) : ℝ :=
  σ.C₀*(σ.x i+1+Real.log (2+σ.L₀ i/(s.params i).r))+2*Real.sqrt (σ.S i)

def SectionSpec.midCount {s : Sequence} (σ : SectionSpec s) (i j : ℕ)
    (X : Row (s.params i).n) : ℕ :=
  (X.filter fun k => σ.B i*(s.params i).r ≤ k.val ∧
    k.val < σ.B i*(s.params i).r+j).card

def SectionSpec.midRate {s : Sequence} (σ : SectionSpec s) (i : ℕ)
    (τ : EndType (σ.B i)) : ℝ :=
  ((s.params i).d-(τ.elim 0 fun z => ∑ cell, (z cell).val) : ℕ)/(σ.middle i : ℝ)

def SectionSpec.carrier₀ {s : Sequence} (σ : SectionSpec s) (i : ℕ)
    (τ : EndType (σ.B i)) : Set (Vec (σ.middle i)) :=
  {g | τ.isSome ∧ ∃ X ∈ s.family i, rowEndType (s.params i).r (σ.B i) X = τ ∧
    ∀ j ≤ σ.middle i, σ.noiseScale i * inner ℝ (prefixVec (σ.middle i) j) g - σ.e i j ≤
      (σ.midCount i j X : ℝ)-σ.midRate i τ*j}

def SectionSpec.carrier {s : Sequence} (σ : SectionSpec s) (i : ℕ)
    (τ : EndType (σ.B i)) : Set (Vec (σ.middle i)) :=
  {g | ∃ x ∈ σ.carrier₀ i τ, ∃ b ∈ σ.edgeBall i, g=x-σ.translation i+b}

def SectionSpec.mass {s : Sequence} (σ : SectionSpec s) (i : ℕ)
    (E : EndType (σ.B i) → Set (Vec (σ.middle i))) : ℝ :=
  ∑ τ, (endTypeLaw (s.params i) (σ.B i)).real {τ} * (stdGaussian (Vec (σ.middle i))).real (E τ)

def SectionSpec.largeOrZero {s : Sequence} (σ : SectionSpec s) : Prop :=
  (∀ i, σ.B i = 0) ∨ Tendsto σ.B atTop atTop

end

end Window.Recover
