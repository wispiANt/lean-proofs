module

public import Joined.Window.Defs

@[expose] public section

/-! Statements shared with the other window packages. -/

open Filter Finset
open scoped BigOperators NNReal Topology

namespace Window

def Stmt_0_3 : Prop :=
  ∀ {Ω : Type} (S : Finset Ω) (f : Ω → ℝ),
    expectation S f = (∑ x ∈ S, f x) / S.card

/-- Hoeffding comparison for finite population draws. -/
def Stmt_0_4 : Prop :=
  ∀ (M k N : ℕ), k ≤ M → ∀ (x : Fin M → Fin N → ℝ)
    (φ : (Fin N → ℝ) → ℝ), ConvexOn ℝ Set.univ φ →
    expectation (slice M k) (fun Y => φ (∑ y ∈ Y, x y)) ≤
      expectation (Finset.univ : Finset (Fin k → Fin M))
        (fun Y => φ (∑ i, x (Y i)))

def Stmt_1_4 : Prop :=
  (∀ (s : Sequence) (K : ℕ → ℕ), RelClose s K ↔
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      (relDistance (s.family i) (block (s.params i) (K i)) : ℝ) ≤
        ε * (block (s.params i) (K i)).card)

noncomputable def rankRatio {a : Parameters} (b : Split a) (j : ℤ) : ℝ :=
  (((b.m : ℝ) - b.K - j) * ((b.g : ℝ) - j)) /
    (((b.K : ℝ) + j + 1) * ((b.N : ℝ) - b.g + j + 1))

def Stmt_21_1 : Prop :=
  (∀ (a : Parameters) (b : Split a) (j : ℤ),
    b.m ≤ a.n → b.K ≤ a.d → (b.rank j).Nonempty →
    b.W (j + 1) / b.W j = rankRatio b j) ∧
  (∀ (a : Parameters) (b : Split a) (i j : ℤ),
    b.m ≤ a.n → b.K ≤ a.d → i ≤ j → (b.rank i).Nonempty → (b.rank j).Nonempty →
    rankRatio b j ≤ rankRatio b i) ∧
  ∀ c₁ : ℝ, 0 < c₁ → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (s : Sequence) (K : ℕ → ℕ), s.Base → PureWidths s K → AssumptionA s K c₁ →
      let b i := Split.pure (s.params i) (K i)
      (∀ᶠ i in atTop, ∀ j : ℤ, |(j : ℝ)| ≤ c * (K i : ℝ) →
        |Real.log ((b i).W j / (b i).W 0) - (b i).ell * j +
          (b i).cStar * (j : ℝ)^2 / (2 * K i)| ≤
          C * (|(j : ℝ)| / K i + |(j : ℝ)|^3 / (K i : ℝ)^2 +
            ((b i).α + (b i).β) * (j : ℝ)^2 / K i)) ∧
      Tendsto (fun i => (b i).ell / ((b i).α + (b i).β)) atTop (𝓝 1) ∧
      Comparable
        (fun i => (((block (s.params i) (K i)).card : ℝ) /
          (slice (s.params i).n (s.params i).d).card))
        (fun i => (b i).W 0 / (b i).H) ∧
      (∀ A : ℝ, 0 < A → ∃ cA CA : ℝ, 0 < cA ∧ 0 < CA ∧
        ∀ᶠ i in atTop, ∀ j : ℤ, |(j : ℝ)| ≤ A / (b i).H →
          cA * (b i).W 0 ≤ (b i).W j ∧ (b i).W j ≤ CA * (b i).W 0) ∧
      (∀ ε : ℝ, 0 < ε → ∃ A : ℝ, 0 < A ∧ ∀ᶠ i in atTop,
        density (slice (s.params i).n (s.params i).d)
          (fun X => ((b i).offset X : ℝ) < -A / (b i).H) ≤ ε * (b i).W 0 / (b i).H)

def Stmt_21_2 : Prop :=
  ∀ c₁ : ℝ, 0 < c₁ → ∃ C : ℝ, 0 < C ∧
    ∀ (s : Sequence) (K K' : ℕ → ℕ), s.Base → PureWidths s K → PureWidths s K' →
      AssumptionA s K c₁ →
      LittleO (fun i => (K' i : ℝ) - K i) (fun i => K i) →
      let b i := Split.pure (s.params i) (K i)
      let b' i := Split.pure (s.params i) (K' i)
      let v i := |(K' i : ℝ) - K i|
      let pathRate i := max (b i).α (b' i).α + max (b i).β (b' i).β
      (∀ᶠ i in atTop, |Real.log ((b' i).W 0 / (b i).W 0)| ≤
        C * v i * (1 / (K i : ℝ) + (pathRate i)^2)) ∧
      (Tendsto (fun i => v i * (b i).H^2) atTop (𝓝 0) →
        LittleO (fun i => relDistance (block (s.params i) (K i)) (block (s.params i) (K' i)))
          (fun i => (block (s.params i) (K i)).card))

def Stmt_22_1 : Prop :=
  ∀ (a : Parameters) (K k : ℕ) (D : Family a.n), a.Valid → width a K ≤ a.n →
    ShiftedMaximum a D →
    (Split.pure a K).lowerMissing D ((a.r - 1) * k) ≤ (Split.pure a K).upper D k

def Stmt_22_2 : Prop :=
  ∀ c₁ δ₀ : ℝ, 0 < c₁ → δ₀ ∈ Set.Ioo 0 1 →
    ∀ (s : Sequence) (K₀ : ℕ → ℕ), s.Base →
      (∀ i, ShiftedMaximum (s.params i) (s.family i)) →
      PureWidths s K₀ → AssumptionA s K₀ c₁ → RelClose s K₀ →
      ∃ K : ℕ → ℕ, PureWidths s K ∧ RelClose s K ∧
        Tendsto (fun i => (K i : ℝ) / (K₀ i : ℝ)) atTop (𝓝 1) ∧
        LittleO (fun i => (K i : ℝ) - K₀ i)
          (fun i => ((Split.pure (s.params i) (K₀ i)).H ^ 2)⁻¹) ∧
        (∀ᶠ i in atTop, ShortWidth s δ₀ K i ≤ ShortWidth s δ₀ K₀ i) ∧
        MinimalWidth s δ₀ K

def Sequence.EventuallyBlock (s : Sequence) : Prop :=
  ∀ᶠ i in atTop, IsBlock (s.params i) (s.family i)

def Sequence.Maximum (s : Sequence) : Prop :=
  ∀ i, ShiftedMaximum (s.params i) (s.family i)

def Sequence.Diffuse (s : Sequence) : Prop :=
  DiffuseClose s fun i => familyTest (s.family i)

def Stmt_G1 : Prop :=
  ∀ (s : Sequence) (lam₀ : ℝ), s.Base → CaseS s lam₀ →
    ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      (((∀ᶠ i in atTop, s.family (φ (ψ i)) = block (s.params (φ (ψ i))) 0) ∧
        lam₀ ≤ Real.log 2) ∨ ((s.subseq (φ ∘ ψ)).Diffuse ∧ Real.log 2 ≤ lam₀))

def Stmt_G2 : Prop :=
  ∀ s : Sequence, s.Base →
    Tendsto (fun i => (s.params i).lam * (s.params i).θ /
      Real.log (1 / (s.params i).θ)) atTop atTop →
    ∃ K : ℕ → ℕ, PureWidths s K ∧ RelClose s K ∧
      Tendsto (fun i => (width (s.params i) (K i) : ℝ) / (s.params i).w) atTop (𝓝 1)

def NearestWidth (a : Parameters) (K : ℕ) (w : ℝ) : Prop :=
  width a K < a.n ∧ ∀ J : ℕ, width a J < a.n →
    |(width a K : ℝ) - w| ≤ |(width a J : ℝ) - w|

def Stmt_G3 : Prop :=
  ∀ s : Sequence, s.Base →
    Tendsto (fun i => (s.params i).lam) atTop atTop →
    BigO (fun i => (s.params i).Zsq) (fun i => Real.log (s.params i).lam) →
    BigO (fun i => Real.log (s.params i).W) (fun i => Real.log (s.params i).lam) →
    ∃ C : ℝ, 0 < C ∧ ∀ (K : ℕ → ℕ), (∀ᶠ i in atTop, NearestWidth (s.params i) (K i) (s.params i).w) →
      ∀ᶠ i in atTop,
        (relDistance (s.family i) (block (s.params i) (K i)) : ℝ) ≤
          C * (Real.log (s.params i).W / (s.params i).lam) ^ (1 / 4 : ℝ) *
            (1 + (s.params i).Z) * (block (s.params i) (K i)).card

def Stmt_G4 : Prop :=
  ∀ s : Sequence, s.Base → Tendsto (fun i => (s.params i).lam) atTop atTop →
    Tendsto (fun i => (s.params i).Z) atTop (𝓝 0) → s.Diffuse

def Stmt_19_1 : Prop :=
  ∀ s : Sequence, s.Base → LocationCase s → s.Diffuse →
    ∀ K : ℕ → ℕ, LocationWidths s K → RelClose s K

def PrecisionBound (s : Sequence) (K : ℕ → ℕ)
    (q : (i : ℕ) → PrecisionScore (s.params i).n) : Prop :=
  let b i := Split.pure (s.params i) (K i)
  let f i := familyTest (s.family i)
  let V i := (q i).normalized (b i)
  let error i := (q i).budget (b i) / (b i).P
  (∃ C : ℝ, 0 < C ∧ ∀ᶠ i in atTop,
    (∀ x y : Fin (s.params i).n, x ≤ y → (x.val < (b i).m ↔ y.val < (b i).m) →
      (q i).coeff x ≤ (q i).coeff y) ∧
    (∑ x ∈ initialSegment (s.params i).n (b i).m, (q i).coeff x) = 0 ∧
    (∑ x ∈ Finset.univ \ initialSegment (s.params i).n (b i).m, (q i).coeff x) = 0 ∧
    maxAbs (q i).coeff ≤ C ∧ |(q i).intercept| ≤ C ∧
    (∀ x y : Fin (s.params i).n, x.val < (b i).m → (b i).m ≤ y.val →
      (q i).coeff x - (q i).coeff y ≤ 1) ∧
    0 ≤ (q i).scale ∧
    (q i).scale^2 = (∑ x, ((q i).coeff x)^2) / (s.params i).r) ∧
  LittleO (fun i => (q i).scale^2) (fun i => K i) ∧
  (∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in atTop,
    expectation (slice (s.params i).n (s.params i).d) (fun X =>
      if |V i X| ≤ A then |V i X| * |f i X - (if 0 ≤ V i X then 1 else 0)| else 0) ≤
      C * error i) ∧
  ∀ δ : ℝ, 0 < δ → LittleO
    (fun i => expectation (slice (s.params i).n (s.params i).d)
      (fun X => if V i X < -δ then f i X else 0)) error

def Stmt_20_1 : Prop :=
  ∀ s : Sequence, s.Base → LocationCase s → s.Diffuse →
    ∀ K : ℕ → ℕ, LocationWidths s K →
      ∃ q : (i : ℕ) → PrecisionScore (s.params i).n, PrecisionBound s K q

def Stmt_X1 (c₁ δ₀ : ℝ) : Prop :=
  ∀ (s : Sequence) (K : ℕ → ℕ), s.Base → s.Maximum → PureWidths s K →
    RelClose s K → AssumptionA s K c₁ →
    let b i := Split.pure (s.params i) (K i)
    let short := ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ i in atTop,
      ShortWidth s δ₀ K i ≤ (K i : ℝ) ^ (1 / 2 - ρ)
    ((∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop, c ≤ (b i).ell * (b i).P) ∨ short) →
    (¬ Tendsto (fun i => (b i).α / (b i).β) atTop (𝓝 1) → short) →
    s.EventuallyBlock

def Stmt_X2 (δ₀ : ℝ) : Prop :=
  ∀ (s : Sequence) (K : ℕ → ℕ), s.Base → s.Maximum → LocationCase s →
    s.Diffuse → LocationWidths s K → RelClose s K →
    ∀ q : (i : ℕ) → PrecisionScore (s.params i).n,
      PrecisionBound s K q → MinimalWidth s δ₀ K →
      (∀ᶠ i in atTop, (Split.pure (s.params i) (K i)).P ^ (99 / 100 : ℝ) ≤
        (q i).scale) → s.EventuallyBlock

def Stmt_W : Prop :=
  ∃ R : ℕ, ∃ η : ℝ, 0 < η ∧
    ∀ (a : Parameters) (D : Family a.n), a.Valid → R ≤ a.r →
      a.r ≤ 100 * a.t → 0 ≤ a.u → 2 * a.d + a.r - 3 < a.N₀ → a.θ ≤ η →
      Shifted D → Admissible a D → DominatesBlocks a D → IsBlock a D


def ChernoffCount {Ω : Type} (S : Finset Ω) (w : Ω → ℝ) (Y : Ω → ℕ) (μ : ℝ) : Prop :=
  (∀ y : ℝ, 0 ≤ y →
    weightedProbability S w (fun x => μ + y ≤ (Y x : ℝ)) ≤
      Real.exp (-(y^2) / (2 * μ + 2 * y / 3)) ∧
    weightedProbability S w (fun x => (Y x : ℝ) ≤ μ - y) ≤
      Real.exp (-(y^2) / (2 * μ))) ∧
  ∀ x : ℝ, 0 ≤ x →
    weightedProbability S w (fun ω => x ≤ |Real.sqrt (Y ω) - Real.sqrt μ|) ≤
      2 * Real.exp (-(x^2) / 2)

def Stmt_2_1 : Prop :=
  (∀ m k : ℕ, k ≤ m → ∀ A : Row m,
    let S := slice m k
    let Y (X : Row m) := (X ∩ A).card
    let μ := (k : ℝ) * A.card / m
    ChernoffCount S (uniformWeight S) Y μ ∧
      ∀ i : ℕ, density S (fun X => i ≤ Y X) ≤ μ ^ i / i.factorial) ∧
  ∀ m : ℕ, ∀ p : Fin m → ℝ, (∀ i, p i ∈ Set.Icc 0 1) →
    ChernoffCount Finset.univ (bernoulliWeight p) bernoulliCount (∑ i, p i)

def Stmt_2_2 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ m k : ℕ, k ≤ m →
    ∀ (b : Fin m → ℝ) (B : ℝ), 0 ≤ B → Centered b → (∀ i, |b i| ≤ B) →
      let S := slice m k
      let p := (k : ℝ) / m
      let V := p * (∑ i, (b i)^2)
      let U := score b
      (∀ s : ℝ, |s| * B ≤ 1 →
        expectation S (fun X => Real.exp (s * U X)) ≤ Real.exp (s^2 * V)) ∧
      (∀ y : ℝ, 0 ≤ y → density S (fun X => y ≤ |U X|) ≤
        2 * Real.exp (-c * min (y^2 / V) (y / B))) ∧
      sliceVariance k U = p * (1 - p) * m * (∑ i, (b i)^2) / ((m : ℝ) - 1) ∧
      expectation S (fun X => (U X)^4) ≤ B^2 * V + 3 * V^2

def Stmt_2_3 : Prop :=
  ∀ m k r : ℕ, k ≤ m → 0 < r → (k : ℝ) / m ≤ 6 / (r : ℝ) →
    (∀ ζ A : ℝ, 0 < ζ → ζ ≤ 1 → 0 ≤ A →
      density (slice m k) (fun X => ∃ y : Fin (m + 1),
        A + ζ * min y.val (m - y.val) / r ≤ |centeredCount k y.val X|) ≤
        4 * Real.exp (-(1 / 108 : ℝ) * ζ * A)) ∧
    ∀ (Y : ℕ) (A : ℝ), 2 * Y ≤ m → 0 ≤ A →
      density (slice m k) (fun X => ∃ y : Fin (Y + 1), A ≤ |centeredCount k y.val X|) ≤
        2 * Real.exp (-(1 / 216 : ℝ) * A * min 1 (A * r / (2 * Y)))

def Stmt_2_11 : Prop :=
  ∀ n k : ℕ, 0 < k → k < n →
    ∀ b b' : Fin n → ℝ, Centered b → Centered b' →
      let p := (k : ℝ) / n
      let κ := (n : ℝ) / (k * ((n : ℝ) - k))
      let U := score b
      let U' := score b'
      let σsq := sliceVariance k U
      let Δ := exchangeDelta b
      let Δ' := exchangeDelta b'
      (∀ X ∈ slice n k,
        expectation (exchanges X) Δ = -κ * U X ∧
        expectation (exchanges X) (fun xy => (Δ xy)^2) / (2 * κ) =
          (((n : ℝ) - 2 * k) * (∑ i ∈ X, (b i)^2) + k * (∑ i, (b i)^2) + 2 * (U X)^2) /
          (2 * n) ∧
        expectation (exchanges X) (fun xy => (Δ xy)^2) / (2 * κ) =
          σsq + (1 - 2 * p) * ((∑ i ∈ X, (b i)^2) - p * (∑ i, (b i)^2)) / 2 +
            ((U X)^2 - σsq) / n) ∧
      ∀ h : ℝ → ℝ, expectation (slice n k) (fun X => U' X * h (U X)) =
        expectation (slice n k) (fun X =>
          expectation (exchanges X) (fun xy => Δ' xy * (h (U X + Δ xy) - h (U X)))) / (2 * κ)

def normalApproximation {n k : ℕ} (b : Fin n → ℝ) (σ error : ℝ) : Prop :=
  ∀ x : ℝ, |density (slice n k) (fun X => score b X ≤ x) - normalCDF (x / σ)| ≤ error

def Stmt_2_13a : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n d : ℕ, 2 * d ≤ n →
    ∀ b : Fin n → ℝ, Centered b → (d : ℝ) * (∑ i, (b i)^2) / ((n : ℝ) - 1) = 1 →
      normalApproximation (k := d) b (Real.sqrt (1 - (d : ℝ) / n)) (C * maxAbs b)

def Stmt_2_13c : Prop :=
  ∀ (n k : ℕ → ℕ) (b : (i : ℕ) → Fin (n i) → ℝ),
    (∀ i, 2 * k i ≤ n i ∧ Centered (b i)) →
    Tendsto (fun i => (k i : ℝ) / n i * ∑ x, (b i x)^2) atTop (𝓝 1) →
    Tendsto (fun i => maxAbs (b i)) atTop (𝓝 0) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      normalApproximation (k := k i) (b i) (Real.sqrt (1 - (k i : ℝ) / n i)) ε


def Stmt_2_6 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ M g r : ℕ, r * g ≤ 4 * M → 8 * g ≤ r * g → 100 ≤ r →
    ∀ (D : Family M) (Δ : ℝ), D ⊆ slice M g → Δ ≤ 1 →
      let γ := density (slice M g) (· ∈ D)
      (∀ y : Fin M, density ((slice M g).filter fun G => y ∈ G) (· ∈ D) ≤ Δ) →
      density (slice M g) (fun G =>
        density (Gᶜ.powersetCard g) (· ∈ D) <
          γ - C * Δ ^ (1/4 : ℝ) / r - C / (r : ℝ)^2) ≤ γ / 8

def Stmt_2_7 : Prop :=
  (∀ (m n k l : ℕ) (f g : RowPair m n → ℝ), k ≤ m → l ≤ n →
    PartIncreasing k l f → PartIncreasing k l g →
      expectation (productSlice m n k l) f * expectation (productSlice m n k l) g ≤
        expectation (productSlice m n k l) (fun X => f X * g X)) ∧
  ∀ (m n k₁ k₂ l₁ l₂ : ℕ) (f g : RowPair m n → ℝ), k₁ + l₁ ≤ m → k₂ + l₂ ≤ n →
    PartIncreasing k₁ k₂ f → PartIncreasing l₁ l₂ g →
      expectation (disjointRowPairs m n k₁ k₂ l₁ l₂) (fun XY => f XY.1 * g XY.2) ≤
        expectation (productSlice m n k₁ k₂) f * expectation (productSlice m n l₁ l₂) g

def Stmt_2_8 : Prop :=
  ∃ C₀ : ℕ, ∀ m n k₁ k₂ l₁ l₂ : ℕ, 5*k₁ ≤ m → 5*l₁ ≤ m → 5*k₂ ≤ n → 5*l₂ ≤ n →
    (C₀ ≤ m ∨ k₁ = 0 ∨ l₁ = 0) → (C₀ ≤ n ∨ k₂ = 0 ∨ l₂ = 0) →
    ∀ A B : Finset (RowPair m n),
      density (disjointRowPairs m n k₁ k₂ l₁ l₂) (fun XY => XY.1 ∈ A ∧ XY.2 ∈ B) ≤
        2 * (density (productSlice m n k₁ k₂) (· ∈ A)) ^ (3/4 : ℝ) *
          (density (productSlice m n l₁ l₂) (· ∈ B)) ^ (1/2 : ℝ)

def Stmt_2_13b : Prop :=
  ∀ (q : ℕ) (A σ₀ : ℝ), 0 < A → 0 < σ₀ →
    ∃ C : ℝ, 0 < C ∧ ∀ (n d : ℕ), q * d ≤ n →
      ∀ (b : Fin n → ℝ) (a : Fin q → ℝ),
        Centered b → (d : ℝ) * (∑ i, (b i)^2) / ((n : ℝ) - 1) = 1 → (∀ i, |a i| ≤ A) →
        let S := disjointRows n d q
        let V (X : Fin q → Row n) := ∑ i, a i * score b (X i)
        let σ := Real.sqrt (expectation S fun X => (V X)^2)
        σ₀ ≤ σ → ∀ x : ℝ,
          |density S (fun X => V X ≤ x) - normalCDF (x / σ)| ≤ C * maxAbs b

def Stmt_2_9 : Prop :=
  ∃ (C₀ : ℕ) (p₀ C : ℝ), 2 < p₀ ∧ 0 < C ∧
    ∀ m a b : ℕ, 0 < a → 0 < b → a ≤ 6*b → b ≤ 6*a →
      5*(a+b) ≤ 4*m → C₀ ≤ a+b →
    ∀ s ∈ ({2, p₀} : Finset ℝ),
      (∀ f : Row m → ℝ,
        let Q (j : ℕ) (X : Row m) := expectation (overlapSlice X b j) f
        lNorm (slice m a) s (fun X => Q 1 X - Q 0 X) ≤
          C / ((a : ℝ) + b) * lNorm (slice m b) s f) ∧
      ∀ (u v : ℕ) (S : Finset (Fin u)) (T : Finset (Fin v))
        (M : Fin u → Fin v → ℝ), UniformMarkov S T M →
        ∀ f : Row m × Fin v → ℝ,
          let Q (j : ℕ) (X : Row m × Fin u) :=
            expectation (overlapSlice X.1 b j)
              (fun Y => ∑ y ∈ T, M X.2 y * f (Y, y))
          lNorm (slice m a ×ˢ S) s (fun X => Q 1 X - Q 0 X) ≤
            C / ((a : ℝ) + b) * lNorm (slice m b ×ˢ T) s f

end Window
