module

public import Joined.Window.Statements

@[expose] public section

open Filter Finset
open scoped Topology

namespace WindowRanks

open Window

/-- The shifted-admissible setting and local block size comparison shared by
§22.3's rank estimates and §23.1. -/
def BoundarySetting (s : Sequence) (K : ℕ → ℕ) (c₁ : ℝ) : Prop :=
  (∀ᶠ i in atTop, (s.params i).Valid ∧ (s.params i).r ≤ 100 * (s.params i).t ∧
    0 ≤ (s.params i).u ∧ 2 * (s.params i).d + (s.params i).r - 3 < (s.params i).N₀ ∧
    Shifted (s.family i) ∧ Admissible (s.params i) (s.family i) ∧
    (block (s.params i) (K i)).card ≤ (s.family i).card) ∧
  Tendsto (fun i => (s.params i).r) atTop atTop ∧
  Tendsto (fun i => (s.params i).θ) atTop (𝓝 0) ∧
  PureWidths s K ∧ AssumptionA s K c₁ ∧ RelClose s K

/-- The pure-split setting at the start of §22.3, after the choice in §22.2. -/
def TailSetting (s : Sequence) (K : ℕ → ℕ) (c₁ δ₀ : ℝ) : Prop :=
  s.Base ∧ (∀ i, ShiftedMaximum (s.params i) (s.family i)) ∧
    PureWidths s K ∧ RelClose s K ∧ AssumptionA s K c₁ ∧
    MinimalWidth s δ₀ K ∧
    let b i := Split.pure (s.params i) (K i)
    let short := ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ i in atTop,
      ShortWidth s δ₀ K i ≤ (K i : ℝ) ^ (1 / (Nat.cast (R := ℝ) 2) - ρ)
    ((∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop, c ≤ (b i).ell * (b i).P) ∨ short) ∧
      (¬ Tendsto (fun i => (b i).α / (b i).β) atTop (𝓝 1) → short)

/-- A split shifted by an initial segment of the outside labels, at the same K. -/
def shiftedSplit (a : Parameters) (K b : ℕ) : Split a :=
  ⟨width a K + b, K⟩

/-- Proposition 22.3, including the moved split with its original K. The
width used for the exponential estimate is that of the pure split. -/
def Stmt_22_3 (c₁ : ℝ) : Prop :=
  ∃ δ₀ C c : ℝ, δ₀ ∈ Set.Ioo 0 1 ∧ 0 < C ∧ 0 < c ∧
    ∀ (s : Sequence) (K b : ℕ → ℕ), TailSetting s K c₁ δ₀ →
      LittleO (fun i => (b i : ℝ)) (fun i => (s.params i).r) →
      let v i := shiftedSplit (s.params i) (K i) (b i)
      let w := ShortWidth s δ₀ K
      ∀ᶠ i in atTop, ∀ L : ℕ, b i ≤ L → C * w i ≤ L →
        (v i).upper (s.family i) L ≤
          C * (v i).W 0 * w i * Real.exp (-(c * (L : ℝ) / w i)) +
          C * Real.exp (-(c * (s.params i).r)) * (v i).lowerMissing (s.family i) 0

/-- §22.3(1), with the transition width from the original pure split. -/
def Stmt_22_3a (c₁ : ℝ) : Prop :=
  ∃ δ₀ C c : ℝ, δ₀ ∈ Set.Ioo 0 1 ∧ Nat.cast (R := ℝ) 4000 ≤ C ∧ 0 < c ∧
    ∀ (s : Sequence) (K b : ℕ → ℕ), TailSetting s K c₁ δ₀ →
      LittleO (fun i => (b i : ℝ)) (fun i => (s.params i).r) →
      let v i := shiftedSplit (s.params i) (K i) (b i)
      let w := ShortWidth s δ₀ K
      ∀ᶠ i in atTop, ∀ j : ℕ, b i < j → C * w i ≤ j →
        (v i).p (s.family i) j ≤
          Real.exp (-(c * min ((j : ℝ) / w i) (s.params i).r))

/-- §22.3(2). The floor uses the shift b and the first positive excess b + 1. -/
def Stmt_22_3b (c₁ : ℝ) : Prop :=
  ∀ (s : Sequence) (K b : ℕ → ℕ), BoundarySetting s K c₁ →
    LittleO (fun i => (b i : ℝ)) (fun i => (s.params i).r) →
    ∀ᶠ i in atTop,
      let a := s.params i
      let v := shiftedSplit a (K i) (b i)
      ∀ j : ℕ, b i < j → j ≤ min v.g (a.r * K i / 10) →
        v.p (s.family i) j ≤
          16 * (a.r : ℝ)^4 * (v.reject (s.family i) ((j - b i - 1) / (a.r - 1)))^2

/-- §22.3(3), the conclusion after converting the two finite crossing
probabilities to weighted rank mass. -/
def Stmt_22_3c (c₁ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (s : Sequence) (K b s' : ℕ → ℕ), BoundarySetting s K c₁ →
      LittleO (fun i => (b i : ℝ)) (fun i => (s.params i).r) →
      let v i := shiftedSplit (s.params i) (K i) (b i)
      Tendsto (fun i => (v i).ell * (v i).P) atTop atTop →
      Tendsto (fun i => (v i).p (s.family i) (- (s' i : ℤ))) atTop (𝓝 1) →
      Tendsto (fun i => (s' i : ℝ) * (v i).ell) atTop (𝓝 0) →
      ∃ error : ℕ → ℝ, LittleO error (fun i => (s.params i).r) ∧
        ∀ᶠ i in atTop, ∀ j : ℕ, b i < j →
          (v i).W j * (v i).p (s.family i) j ≤
            C * (v i).W 0 * Real.exp (-(7 * (v i).ell * j) + error i)

/-- §22.3(4), with the review's separate comparison window and geometric
remainder. Here L is inclusive, whereas Split.upper takes a strict cutoff. -/
def Stmt_22_3d (c₁ : ℝ) : Prop :=
  ∀ c : ℝ, 0 < c → ∃ C c' : ℝ, 0 < C ∧ 0 < c' ∧
    ∀ (s : Sequence) (K b : ℕ → ℕ), BoundarySetting s K c₁ →
      LittleO (fun i => (b i : ℝ)) (fun i => (s.params i).r) →
      let v i := shiftedSplit (s.params i) (K i) (b i)
      ∀ᶠ i in atTop,
        let a := s.params i
        let J := min (v i).g (a.r * K i / 10)
        (∀ L : ℕ, b i < L → L ≤ J →
          (∀ j : ℕ, L ≤ j → (v i).p (s.family i) j ≤ Real.exp (-(c * a.r))) →
          (v i).upper (s.family i) (L - 1) ≤
            C * Real.exp (-(c' * a.r)) *
              (v i).lowerMissing (s.family i) ((L - b i - 1) / (a.r - 1))) ∧
        (∀ L : ℕ, J < L →
          (v i).upper (s.family i) (L - 1) ≤
            ((Nat.cast (R := ℝ) 2) * (v i).W J * (v i).p (s.family i) J) / (Nat.cast (R := ℝ) 2)^(L - J))

/-- §22.4. The offset quantifiers are inside the eventual bounds. -/
def Stmt_22_4 (c₁ δ₀ : ℝ) : Prop :=
  (∃ C : ℝ, 0 < C ∧ ∀ (s : Sequence) (K : ℕ → ℕ), TailSetting s K c₁ δ₀ →
    let b i := Split.pure (s.params i) (K i)
    let w := ShortWidth s δ₀ K
    ∀ᶠ i in atTop,
      (b i).lowerMissing (s.family i) 0 ≤ C * w i * (b i).W 0 ∧
      ∀ l : ℕ, 1 ≤ l → (l : ℝ) ≤ 1 / (b i).H →
        (b i).reject (s.family i) l ≤ C * w i / l) ∧
  ∀ p : ℝ, 0 < p → ∃ C : ℝ, 0 < C ∧
    ∀ (s : Sequence) (K : ℕ → ℕ), TailSetting s K c₁ δ₀ →
      let b i := Split.pure (s.params i) (K i)
      let w := ShortWidth s δ₀ K
      ∀ᶠ i in atTop,
        (∀ L : ℕ, (b i).upper (s.family i) L ≤
          C * (b i).W 0 * w i * (1 + (L : ℝ) / w i) ^ (-p)) ∧
        (∀ l : ℕ, 1 ≤ l → (l : ℝ) ≤ 1 / (b i).H →
          (b i).p (s.family i) l ≤ C * (w i / l) ^ p)

/-- §23.1. The size comparison concerns the given block at width K, and the
conclusion identifies that same block. -/
def Stmt_23_1 : Prop :=
  ∀ (s : Sequence) (K : ℕ → ℕ) (c₁ : ℝ), 0 < c₁ →
    BoundarySetting s K c₁ →
    Tendsto (fun i => (Split.pure (s.params i) (K i)).p (s.family i) 0) atTop (𝓝 1) →
    ∀ᶠ i in atTop, s.family i = block (s.params i) (K i)

/-- Uniform chain sampling uses the two independent part permutations. -/
abbrev ChainOrders {a : Parameters} (b : Split a) :=
  Equiv.Perm (Fin b.m) × Equiv.Perm (Fin b.N)

def chainOfOrders {a : Parameters} {b : Split a} (orders : ChainOrders b) : Chain b :=
  ⟨orders.1, orders.2⟩

/-- The bounded nested tests of (T), with each rank in the clip feasible. -/
def RankTests {a : Parameters} (b : Split a) (M : ℕ) (L : ℤ)
    (f : ℤ → Test a.n) : Prop :=
  b.m ≤ a.n ∧ b.K ≤ a.d ∧ M ≤ b.K ∧ b.K + M ≤ b.m ∧
  M ≤ b.g ∧ b.g + M ≤ b.N ∧ -(M : ℤ) ≤ L ∧ L ≤ M ∧
  (∀ j, ShiftedTest (d := a.d) (f j)) ∧
  (∀ X, f (- (M : ℤ)) X = 1) ∧
  (∀ j > L, ∀ X, f j X = 0) ∧
  ∀ (c : Chain b) (j : ℤ), -(M : ℤ) ≤ j → j < M →
    f (j + 1) (c.row (j + 1)) ≤ f j (c.row j)

/-- The conditional expected cutoff given the chain. For nested tests with
a common private coin this is the sum of the survival probabilities. -/
noncomputable def meanCutoff {a : Parameters} {b : Split a} (M : ℕ)
    (f : ℤ → Test a.n) (c : Chain b) : ℝ :=
  -(M : ℝ) + ∑ i ∈ range (M + M),
    f ((i : ℤ) + 1 - M) (c.row ((i : ℤ) + 1 - M))

def CenteredOnParts {a : Parameters} (b : Split a) (c : Fin a.n → ℝ) : Prop :=
  (∑ x ∈ initialSegment a.n b.m, c x) = 0 ∧
  (∑ x ∈ (initialSegment a.n b.m)ᶜ, c x) = 0

/-- Orthogonality of the cutoff residual to constants and centered linear
functions of the central row. -/
def CutoffProjection {a : Parameters} (b : Split a) (M : ℕ) (f : ℤ → Test a.n)
    (μ : ℝ) (c : Fin a.n → ℝ) : Prop :=
  CenteredOnParts b c ∧
    let res (o : ChainOrders b) :=
      meanCutoff M f (chainOfOrders o) - μ - score c ((chainOfOrders o).row 0)
    expectation univ res = 0 ∧
    ∀ d : Fin a.n → ℝ, CenteredOnParts b d →
      expectation univ (fun o : ChainOrders b => res o * score d ((chainOfOrders o).row 0)) = 0

/-- §24.1 on the nondegenerate central slices in (T). -/
def Stmt_24_1 : Prop :=
  ∀ (a : Parameters) (b : Split a) (M : ℕ) (L : ℤ) (f : ℤ → Test a.n),
    RankTests b M L f → 0 < b.K → b.K < b.m → 0 < b.g → b.g < b.N →
    ∀ (μ : ℝ) (c : Fin a.n → ℝ), CutoffProjection b M f μ c →
      (∀ x y, x ≤ y → (x.val < b.m ↔ y.val < b.m) → c x ≤ c y) ∧
      (∀ x, x.val < b.m → c x ≤ 1) ∧
      (∀ x, b.m ≤ x.val → -1 ≤ c x) ∧
      ∀ x, |c x| ≤ (M : ℝ) + M + 1

end WindowRanks
