module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Probability.Distributions.Gaussian.Real

@[expose] public section

open Filter Finset
open scoped BigOperators NNReal Topology

namespace Window

abbrev Row (n : ℕ) := Finset (Fin n)
abbrev Family (n : ℕ) := Finset (Row n)

structure Parameters where
  r : ℕ
  t : ℕ
  n : ℕ
  d : ℕ
  deriving DecidableEq

def Parameters.Valid (a : Parameters) : Prop :=
  3 ≤ a.r ∧ 1 ≤ a.t ∧ a.t + a.d ≤ a.n
  deriving Decidable

/-- Signed excess, before imposing the nonnegativity requirement in Theorem W. -/
def Parameters.u (a : Parameters) : ℤ := (a.r : ℤ) * a.d - a.n

def Parameters.N₀ (a : Parameters) : ℕ := a.n - a.t

noncomputable def Parameters.lam (a : Parameters) : ℝ := (a.t : ℝ) / a.r
noncomputable def Parameters.U (a : Parameters) : ℝ := (a.u : ℝ) / a.r
noncomputable def Parameters.p (a : Parameters) : ℝ := (a.d : ℝ) / a.n
noncomputable def Parameters.θ (a : Parameters) : ℝ := ((a.t : ℝ) + a.u) / a.N₀
noncomputable def Parameters.ϑ (a : Parameters) : ℝ := ((a.t : ℝ) + a.t + a.u) / a.n
noncomputable def Parameters.W (a : Parameters) : ℝ := a.lam / a.ϑ
noncomputable def Parameters.w (a : Parameters) : ℝ := a.r * a.W
noncomputable def Parameters.Zsq (a : Parameters) : ℝ :=
  4 * a.t * ((a.t : ℝ) + a.u) / (a.n * (a.r : ℝ)^2 * a.p * (1 - a.p))
noncomputable def Parameters.Z (a : Parameters) : ℝ := Real.sqrt a.Zsq

def initialSegment (n v : ℕ) : Row n := Finset.univ.filter fun x => x.val < v

def prefixCount {n : ℕ} (v : ℕ) (X : Row n) : ℕ :=
  (X ∩ initialSegment n v).card

def slice (n k : ℕ) : Family n := (Finset.univ : Row n).powersetCard k

def rightShift {n : ℕ} (X : Row n) (x y : Fin n) : Row n := insert y (X.erase x)

def Shifted {n : ℕ} (D : Family n) : Prop :=
  ∀ X : Row n, ∀ x y : Fin n, X ∈ D → x ∈ X → y ∉ X → x < y →
    rightShift X x y ∈ D
  deriving Decidable

/-- Complement form of FranklLarge.Admissible in earlier work on this problem -/
def Admissible (a : Parameters) (D : Family a.n) : Prop :=
  (∀ X : Row a.n, X ∈ D → X.card = a.d) ∧
  ∀ X : Fin a.r → Row a.n, (∀ j, X j ∈ D) →
    a.t ≤ (Finset.univ.filter fun x => ∀ j, x ∉ X j).card
  deriving Decidable

def width (a : Parameters) (K : ℕ) : ℕ := a.t + a.r * K

def block (a : Parameters) (K : ℕ) : Family a.n :=
  (slice a.n a.d).filter fun X => prefixCount (width a K) X ≤ K

def IsBlock (a : Parameters) (D : Family a.n) : Prop :=
  ∃ K : ℕ, width a K ≤ a.n ∧ D = block a K

def DominatesBlocks (a : Parameters) (D : Family a.n) : Prop :=
  ∀ K : ℕ, width a K ≤ a.n → (block a K).card ≤ D.card

def ShiftedMaximum (a : Parameters) (D : Family a.n) : Prop :=
  Shifted D ∧ Admissible a D ∧
    ∀ E : Family a.n, Shifted E → Admissible a E → E.card ≤ D.card

structure Sequence where
  params : ℕ → Parameters
  family : (i : ℕ) → Family (params i).n

def Sequence.Base (s : Sequence) : Prop :=
  (∀ i, (s.params i).Valid ∧ (s.params i).r ≤ 100 * (s.params i).t ∧
    0 ≤ (s.params i).u ∧ 2 * (s.params i).d + (s.params i).r - 3 < (s.params i).N₀ ∧
    Shifted (s.family i) ∧ Admissible (s.params i) (s.family i) ∧
    DominatesBlocks (s.params i) (s.family i)) ∧
  Tendsto (fun i => (s.params i).r) atTop atTop ∧
  Tendsto (fun i => (s.params i).θ) atTop (𝓝 0)

def Sequence.subseq (s : Sequence) (φ : ℕ → ℕ) : Sequence :=
  ⟨fun i => s.params (φ i), fun i => s.family (φ i)⟩

def LittleO (f g : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, |f i| ≤ ε * |g i|

def BigO (f g : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in atTop, |f i| ≤ C * |g i|

def Comparable (f g : ℕ → ℝ) : Prop := BigO f g ∧ BigO g f

noncomputable def expectation {Ω : Type*} (S : Finset Ω) (f : Ω → ℝ) : ℝ :=
  (∑ x ∈ S, f x) / S.card

noncomputable def density {Ω : Type*} (S : Finset Ω) (E : Ω → Prop)
    [DecidablePred E] : ℝ :=
  ((S.filter E).card : ℝ) / S.card

/-- An independent private draw is modelled by a separate product coordinate. -/
noncomputable def privateExpectation {Ω Ω' : Type*} (S : Finset Ω) (T : Finset Ω')
    (f : Ω → Ω' → ℝ) : ℝ :=
  expectation (S ×ˢ T) fun xy => f xy.1 xy.2

noncomputable def normalDensity (x : ℝ) : ℝ := ProbabilityTheory.gaussianPDFReal 0 1 x

noncomputable def normalCDF (x : ℝ) : ℝ :=
  ((ProbabilityTheory.gaussianReal 0 1) (Set.Iic x)).toReal

noncomputable def lNorm {Ω : Type*} (S : Finset Ω) (h : ℝ) (f : Ω → ℝ) : ℝ :=
  (expectation S fun x => |f x| ^ h) ^ (1 / h)

def fallingFactorial (x j : ℕ) : ℕ := x.descFactorial j

def relDistance {n : ℕ} (D E : Family n) : ℕ := ((D \ E) ∪ (E \ D)).card

def RelClose (s : Sequence) (K : ℕ → ℕ) : Prop :=
  LittleO (fun i => relDistance (s.family i) (block (s.params i) (K i)))
    (fun i => (block (s.params i) (K i)).card)

abbrev Test (n : ℕ) := Row n → ℝ

def ShiftedTest {n d : ℕ} (f : Test n) : Prop :=
  (∀ X ∈ slice n d, f X ∈ Set.Icc 0 1) ∧
  ∀ X ∈ slice n d, ∀ x ∈ X, ∀ y ∉ X, x < y → f X ≤ f (rightShift X x y)

noncomputable def familyTest {n : ℕ} (D : Family n) : Test n :=
  fun X => if X ∈ D then 1 else 0

noncomputable def score {n : ℕ} (c : Fin n → ℝ) (X : Row n) : ℝ := ∑ x ∈ X, c x

noncomputable def maxAbs {n : ℕ} (c : Fin n → ℝ) : ℝ :=
  ↑(Finset.univ.sup (fun x => (Real.toNNReal |c x|)) : ℝ≥0)

def DiffuseClose (s : Sequence) (f : (i : ℕ) → Test (s.params i).n) : Prop :=
  (∀ i, ShiftedTest (d := (s.params i).d) (f i)) ∧
  ∃ c : (i : ℕ) → Fin (s.params i).n → ℝ,
    (∀ᶠ i in atTop, Monotone (c i) ∧ ∑ x, c i x = 0 ∧
      (s.params i).p * (∑ x, (c i x)^2) = 1) ∧
    Tendsto (fun i => maxAbs (c i)) atTop (𝓝 0) ∧
    Tendsto (fun i => expectation (slice (s.params i).n (s.params i).d)
      fun X => |f i X - (if 0 ≤ score (c i) X then 1 else 0)|) atTop (𝓝 0)

structure Split (a : Parameters) where
  m : ℕ
  K : ℕ
  deriving DecidableEq

def Split.pure (a : Parameters) (K : ℕ) : Split a := ⟨width a K, K⟩

def Split.N {a : Parameters} (b : Split a) : ℕ := a.n - b.m
def Split.g {a : Parameters} (b : Split a) : ℕ := a.d - b.K
def Split.offset {a : Parameters} (b : Split a) (X : Row a.n) : ℤ :=
  (prefixCount b.m X : ℤ) - b.K

def Split.rank {a : Parameters} (b : Split a) (j : ℤ) : Family a.n :=
  (slice a.n a.d).filter fun X => b.offset X = j

noncomputable def Split.P {a : Parameters} (b : Split a) : ℝ := Real.sqrt b.K
noncomputable def Split.a {a : Parameters} (b : Split a) : ℝ := (b.K : ℝ) / b.m
noncomputable def Split.e {a : Parameters} (b : Split a) : ℝ := (b.g : ℝ) / b.N
noncomputable def Split.α {a : Parameters} (b : Split a) : ℝ := 1 - a.r * b.a
noncomputable def Split.β {a : Parameters} (b : Split a) : ℝ := a.r * b.e - 1
noncomputable def Split.ell {a : Parameters} (b : Split a) : ℝ :=
  Real.log (b.e * (1 - b.a) / (b.a * (1 - b.e)))
noncomputable def Split.H {a : Parameters} (b : Split a) : ℝ := b.ell + 1 / b.P
noncomputable def Split.cStar {a : Parameters} (b : Split a) : ℝ :=
  (1 + (b.K : ℝ) / b.g) / (1 - 1 / a.r)

noncomputable def Split.W {a : Parameters} (b : Split a) (j : ℤ) : ℝ :=
  ((b.rank j).card : ℝ) / (slice a.n a.d).card

noncomputable def Split.p {a : Parameters} (b : Split a) (D : Family a.n) (j : ℤ) : ℝ :=
  (((b.rank j) ∩ D).card : ℝ) / (b.rank j).card

/-- Zero missing mass on an empty rank. -/
noncomputable def Split.reject {a : Parameters} (b : Split a) (D : Family a.n) (l : ℕ) : ℝ :=
  (((b.rank (- (l : ℤ))) \ D).card : ℝ) / (b.rank (- (l : ℤ))).card

noncomputable def Split.upper {a : Parameters} (b : Split a) (D : Family a.n) (k : ℕ) : ℝ :=
  density (slice a.n a.d) fun X => X ∈ D ∧ (k : ℤ) < b.offset X

noncomputable def Split.lowerMissing {a : Parameters} (b : Split a) (D : Family a.n)
    (k : ℕ) : ℝ := density (slice a.n a.d) fun X => X ∉ D ∧ b.offset X ≤ - (k : ℤ)

structure Chain {a : Parameters} (b : Split a) where
  inside : Equiv.Perm (Fin b.m)
  outside : Equiv.Perm (Fin b.N)

def Chain.row {a : Parameters} {b : Split a} (c : Chain b) (j : ℤ) : Row a.n :=
  Finset.univ.filter fun x =>
    if h : x.val < b.m then
      ((c.inside.symm ⟨x.val, h⟩).val : ℤ) < (b.K : ℤ) + j
    else if h' : x.val - b.m < b.N then
      ((c.outside.symm ⟨x.val - b.m, h'⟩).val : ℤ) < (b.g : ℤ) - j
    else False

structure Designations (n : ℕ) where
  holes : Row n
  repeats : Row n
  markedHoles : Row n
  markedRepeats : Row n
  holes_disjoint_repeats : Disjoint holes repeats
  markedHoles_subset : markedHoles ⊆ holes
  markedRepeats_subset : markedRepeats ⊆ repeats

def AssumptionA (s : Sequence) (K : ℕ → ℕ) (c₁ : ℝ) : Prop :=
  let b i := Split.pure (s.params i) (K i)
  Tendsto K atTop atTop ∧
  (∀ᶠ i in atTop, c₁ * (K i : ℝ) ≤ (b i).g) ∧
  Tendsto (fun i => (b i).α + (b i).β) atTop (𝓝 0) ∧
  (Tendsto (fun i => (b i).α / (b i).β) atTop (𝓝 1) ∨
    Comparable (fun i => (b i).α) (fun i => (b i).β) ∧
    BigO (fun i => (b i).α + (b i).β) (fun i => 1 / (K i : ℝ)))

def PureWidths (s : Sequence) (K : ℕ → ℕ) : Prop :=
  ∀ᶠ i in atTop, K i ≤ (s.params i).d ∧ width (s.params i) (K i) < (s.params i).n

noncomputable def Split.transition {a : Parameters} (b : Split a) (D : Family a.n)
    (δ₀ : ℝ) : ℕ := sInf {l : ℕ | 1 ≤ l ∧ b.reject D l ≤ δ₀}

noncomputable def ShortWidth (s : Sequence) (δ₀ : ℝ) (K : ℕ → ℕ) : ℕ → ℝ :=
  fun i => ((Split.pure (s.params i) (K i)).transition (s.family i) δ₀ : ℝ)

def MinimalWidth (s : Sequence) (δ₀ : ℝ) (K : ℕ → ℕ) : Prop :=
  ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ (C : ℝ), 0 < C →
    ∀ K' : ℕ → ℕ, PureWidths (s.subseq φ) K' →
      (∀ᶠ i in atTop, |(K' i : ℝ) - K (φ i)| ≤ C * (ShortWidth s δ₀ K (φ i))^2) →
      ¬ LittleO (ShortWidth (s.subseq φ) δ₀ K') (fun i => ShortWidth s δ₀ K (φ i))

def CaseS (s : Sequence) (lam₀ : ℝ) : Prop :=
  1 / 100 ≤ lam₀ ∧ Tendsto (fun i => (s.params i).lam) atTop (𝓝 lam₀)

def CaseC (s : Sequence) : Prop :=
  Tendsto (fun i => (s.params i).lam) atTop atTop ∧
  Tendsto (fun i => (s.params i).Zsq / Real.log (s.params i).lam) atTop atTop

def CaseE (s : Sequence) : Prop :=
  Tendsto (fun i => (s.params i).lam) atTop atTop ∧
  BigO (fun i => (s.params i).Zsq) (fun i => Real.log (s.params i).lam) ∧
  ((∃ c₀ : ℝ, 0 < c₀ ∧ ∀ᶠ i in atTop, c₀ ≤ (s.params i).Z) ∨
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ i in atTop, (s.params i).W ^ ρ ≤ (s.params i).lam)

def CaseDelta (s : Sequence) : Prop :=
  Tendsto (fun i => (s.params i).lam) atTop atTop ∧
  Tendsto (fun i => (s.params i).Z) atTop (𝓝 0) ∧
  LittleO (fun i => Real.log (s.params i).lam) (fun i => Real.log (s.params i).W)

def LocationCase (s : Sequence) : Prop :=
  (∃ lam₀ : ℝ, CaseS s lam₀ ∧ Real.log 2 ≤ lam₀) ∨ CaseDelta s

noncomputable def Parameters.locationA (a : Parameters) : ℝ := a.lam - 2 / 3
noncomputable def Parameters.locationB (a : Parameters) : ℝ := a.lam + a.U - 1 / 3
noncomputable def Parameters.locationX (a : Parameters) : ℝ :=
  a.locationA / (a.locationA + a.locationB)
noncomputable def Parameters.locationWidth (a : Parameters) : ℝ := a.locationX * a.n
noncomputable def Parameters.locationZ (a : Parameters) : ℝ :=
  2 * Real.sqrt (a.locationA * a.locationB / a.d)

def LocationWidths (s : Sequence) (K : ℕ → ℕ) : Prop :=
  PureWidths s K ∧
    Tendsto (fun i => (width (s.params i) (K i) : ℝ) / (s.params i).locationWidth)
      atTop (𝓝 1)

def εAdmissible (r n d : ℕ) (ε : ℝ) (f : Test n) : Prop :=
  ∀ X : Fin r → Row n, (∀ j, X j ∈ slice n d ∧ 0 < f (X j)) →
    ε * r ≤ ((Finset.univ.filter fun x => ∀ j, x ∉ X j).card : ℝ)

def HomogeneousScores (n d : ℕ) (c : Fin n → ℝ) : Prop :=
  Monotone c ∧ ∑ x, c x = 0 ∧ (d : ℝ) * (∑ x, (c x)^2) / (n - 1 : ℕ) = 1

structure PrecisionScore (n : ℕ) where
  coeff : Fin n → ℝ
  intercept : ℝ
  scale : ℝ

noncomputable def PrecisionScore.residual {a : Parameters} (b : Split a)
    (q : PrecisionScore a.n) (X : Row a.n) : ℝ :=
  score q.coeff X - b.offset X + q.intercept

noncomputable def PrecisionScore.normalized {a : Parameters} (b : Split a)
    (q : PrecisionScore a.n) (X : Row a.n) : ℝ :=
  q.residual b X / b.P

noncomputable def PrecisionScore.budget {a : Parameters} (b : Split a)
    (q : PrecisionScore a.n) : ℝ := 1 + a.lam * q.scale^2 / b.K

section Examples

private abbrev exampleParameters : Parameters := ⟨3, 1, 4, 2⟩

example : exampleParameters.Valid := by decide
example : exampleParameters.u = 2 := by decide
example : exampleParameters.N₀ = 3 := by decide
example : initialSegment 4 2 = {0, 1} := by decide
example : prefixCount 2 ({1, 3} : Row 4) = 1 := by decide
example : (slice 4 2).card = 6 := by decide
example : rightShift ({0, 1} : Row 4) 0 3 = {1, 3} := by decide
example : (block exampleParameters 0).card = 3 := by decide
example : Shifted (block exampleParameters 0) := by decide
example : Admissible ⟨3, 1, 2, 1⟩ (block ⟨3, 1, 2, 1⟩ 0) := by decide
example : fallingFactorial 5 3 = 60 := by decide
example : relDistance ({{0}} : Family 4) {{1}} = 2 := by decide
example : width exampleParameters 1 = 4 := by decide
example : (Split.pure exampleParameters 0).N = 3 := by decide
example : (Split.pure exampleParameters 0).g = 2 := by decide
example : (Split.pure exampleParameters 0).offset ({0, 1} : Row 4) = 1 := by decide
example : ((Split.pure exampleParameters 0).rank 0).card = 3 := by decide
example :
    (Chain.mk (b := Split.pure exampleParameters 0) (Equiv.refl _) (Equiv.refl _)).row 0 =
      {1, 2} := by decide

end Examples


/-- Finite expectation with explicitly specified weights. -/
noncomputable def weightedExpectation {Ω : Type*} (S : Finset Ω) (weight f : Ω → ℝ) : ℝ :=
  ∑ x ∈ S, weight x * f x

noncomputable def weightedProbability {Ω : Type*} (S : Finset Ω) (weight : Ω → ℝ)
    (E : Ω → Prop) [DecidablePred E] : ℝ := ∑ x ∈ S.filter E, weight x

noncomputable def uniformWeight {Ω : Type*} [DecidableEq Ω] (S : Finset Ω) (x : Ω) : ℝ :=
  if x ∈ S then 1 / (S.card : ℝ) else 0

noncomputable def bernoulliWeight {m : ℕ} (p : Fin m → ℝ) (outcome : Fin m → Bool) : ℝ :=
  ∏ i, if outcome i then p i else 1 - p i

def bernoulliCount {m : ℕ} (outcome : Fin m → Bool) : ℕ :=
  (Finset.univ.filter fun i => outcome i = true).card

example : bernoulliCount (fun i : Fin 3 => i ≠ 1) = 2 := by decide

noncomputable def sliceVariance {n : ℕ} (k : ℕ) (f : Test n) : ℝ :=
  expectation (slice n k) fun X => (f X - expectation (slice n k) f)^2

noncomputable def centeredCount {m : ℕ} (k y : ℕ) (X : Row m) : ℝ :=
  prefixCount y X - (k : ℝ) * y / m

def Centered {n : ℕ} (b : Fin n → ℝ) : Prop := ∑ i, b i = 0

def exchanges {n : ℕ} (X : Row n) : Finset (Fin n × Fin n) := X ×ˢ Xᶜ

noncomputable def exchangeDelta {n : ℕ} (b : Fin n → ℝ) (xy : Fin n × Fin n) : ℝ :=
  b xy.2 - b xy.1

example : (exchanges ({0, 1} : Row 4)).card = 4 := by decide


abbrev RowPair (m n : ℕ) := Row m × Row n

def productSlice (m n k l : ℕ) : Finset (RowPair m n) := slice m k ×ˢ slice n l

def PartDisjoint {m n : ℕ} (X Y : RowPair m n) : Prop :=
  Disjoint X.1 Y.1 ∧ Disjoint X.2 Y.2
  deriving Decidable

def disjointRowPairs (m n k₁ k₂ l₁ l₂ : ℕ) : Finset (RowPair m n × RowPair m n) :=
  (productSlice m n k₁ k₂ ×ˢ productSlice m n l₁ l₂).filter fun XY =>
    PartDisjoint XY.1 XY.2

def PartIncreasing {m n : ℕ} (k l : ℕ) (f : RowPair m n → ℝ) : Prop :=
  (∀ X ∈ productSlice m n k l, ∀ x ∈ X.1, ∀ y ∉ X.1, x < y →
    f X ≤ f (rightShift X.1 x y, X.2)) ∧
  ∀ X ∈ productSlice m n k l, ∀ x ∈ X.2, ∀ y ∉ X.2, x < y →
    f X ≤ f (X.1, rightShift X.2 x y)

def disjointRows (n k q : ℕ) : Finset (Fin q → Row n) :=
  Finset.univ.filter fun X =>
    (∀ i, X i ∈ slice n k) ∧ (∀ i j : Fin q, i ≠ j → Disjoint (X i) (X j))

example : (productSlice 2 3 1 2).card = 6 := by decide
example : (disjointRowPairs 2 2 1 1 1 1).card = 4 := by decide
example : (disjointRows 3 1 2).card = 6 := by decide

def overlapSlice {m : ℕ} (X : Row m) (b j : ℕ) : Family m :=
  (slice m b).filter fun Y => (X ∩ Y).card = j

/-- A kernel sending the uniform law on `S` to the uniform law on `T`. -/
def UniformMarkov {A B : Type} (S : Finset A) (T : Finset B) (M : A → B → ℝ) : Prop :=
  S.Nonempty ∧ T.Nonempty ∧ (∀ x ∈ S, ∀ y ∈ T, 0 ≤ M x y) ∧
  (∀ x ∈ S, ∑ y ∈ T, M x y = 1) ∧
  ∀ y ∈ T, expectation S (fun x => M x y) = 1 / T.card

example : (overlapSlice ({0, 1} : Row 4) 2 0).card = 1 := by decide
example : (overlapSlice ({0, 1} : Row 4) 2 1).card = 4 := by decide

end Window
