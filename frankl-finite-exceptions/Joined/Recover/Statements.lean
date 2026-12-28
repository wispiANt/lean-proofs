module

public import Joined.Window.Statements

@[expose] public section

open Filter Finset
open scoped BigOperators NNReal Topology

namespace Window.Recover

open Classical

/-- Theorem 8.1 uses the missing fraction in the star itself. -/
def Stmt_8_1 : Prop :=
  ∀ (s : Sequence) (lam₀ : ℝ), s.Base → CaseS s lam₀ →
    Tendsto (fun i => density (block (s.params i) 0) (· ∉ s.family i)) atTop (𝓝 0) →
    ∀ᶠ i in atTop, s.family i = block (s.params i) 0

/-- The one-hit probability for a sample of positive size, with zero for an empty sample. -/
noncomputable def oneHit (N L r : ℕ) : ℝ :=
  if L = 0 then 0 else (r : ℝ) * (N - r).choose (L - 1) / N.choose L

noncomputable def hitMean (N L r : ℕ) : ℝ :=
  (r : ℝ) * L / N

noncomputable def pureAtom (a : Parameters) (j : ℕ) : ℝ :=
  ((width a j).choose j : ℝ) * (a.n - width a j).choose (a.d - j)

noncomputable def hitLogProfile (r : ℕ) (x : ℝ) : ℝ :=
  Real.log x + ((r : ℝ) - 1) * Real.log (1 - x / r)

def Stmt_10_1_ratio : Prop :=
  ∀ (a : Parameters) (j : ℕ), 0 < a.r → j < a.d →
    width a (j + 1) ≤ a.n →
    0 < pureAtom a j → 0 < pureAtom a (j + 1) →
    pureAtom a (j + 1) / pureAtom a j =
      oneHit (a.n - width a j) (a.d - j) a.r /
        oneHit (width a (j + 1)) (j + 1) a.r

def Stmt_10_1_markov : Prop :=
  ∀ (N L r : ℕ), r ≤ N → L ≤ N → oneHit N L r ≤ hitMean N L r

def Stmt_10_1_tail : Prop :=
  ∀ (N L r : ℕ), r ≤ N → L ≤ N → 1 ≤ hitMean N L r →
    oneHit N L r ≤ Real.exp (-((hitMean N L r - 1)^2 / (((2 : ℕ) : ℝ) * hitMean N L r)))

def Stmt_10_1_log : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (N L r : ℕ), 0 < r → 4 * r ≤ N → 0 < L →
    hitMean N L r ≤ (r : ℝ) / ((4 : ℕ) : ℝ) →
    |Real.log (oneHit N L r) - hitLogProfile r (hitMean N L r)| ≤
      C * (1 + hitMean N L r)^2 / L

/-- The large-deviation hypothesis of G2. -/
def DeviationRegime (s : Sequence) : Prop :=
  Tendsto (fun i => (s.params i).lam * (s.params i).θ /
    Real.log (1 / (s.params i).θ)) atTop atTop

def feasibleWidths (a : Parameters) : Finset ℕ :=
  (range (a.d + 1)).filter fun j => width a j ≤ a.n

noncomputable def peakAtom (a : Parameters) : ℝ :=
  let atoms := insert 0 ((feasibleWidths a).image (pureAtom a))
  atoms.max' ⟨0, mem_insert_self _ _⟩

noncomputable def distantAtomMass (a : Parameters) (ρ : ℝ) : ℝ :=
  ∑ j ∈ (feasibleWidths a).filter (fun j => ((2 : ℕ) : ℝ) * ρ * a.w < |(width a j : ℝ) - a.w|),
    pureAtom a j

noncomputable def Stmt_10_2 : Prop :=
  ∀ (s : Sequence), s.Base → DeviationRegime s →
    ∀ ρ : ℝ, 0 < ρ → ρ < 1 / ((8 : ℕ) : ℝ) →
      LittleO (fun i => distantAtomMass (s.params i) ρ)
        (fun i => peakAtom (s.params i))

/-- The centered prefix used in §10, with a zero at the row's first class. -/
noncomputable def centeredAtWidth (a : Parameters) (X : Row a.n) (v : ℕ) : ℝ :=
  (prefixCount v X : ℝ) - ((v : ℝ) - a.t) / a.r

def nearbyClass (a : Parameters) (b : ℝ) (J : ℕ) (X : Row a.n) : Prop :=
  ∃ j ∈ feasibleWidths a, |(j : ℝ) - J| ≤ b / a.ϑ^2 ∧ prefixCount (width a j) X = j

noncomputable def barrierHeight (a : Parameters) (J : ℕ) (X : Row a.n) : ℝ :=
  let heights := insert 0 ((range (a.n + 1)).image fun (v : ℕ) =>
    a.ϑ * (a.ϑ * |(v : ℝ) - width a J| / (((4 : ℕ) : ℝ) * a.r) - centeredAtWidth a X v))
  heights.max' ⟨0, mem_insert_self _ _⟩

def LocalWidthScale (s : Sequence) (ρ : ℕ → ℝ) : Prop :=
  Tendsto ρ atTop (𝓝 0) ∧
  Tendsto (fun i => ρ i * (s.params i).ϑ * (s.params i).lam) atTop atTop ∧
  LittleO (fun i => distantAtomMass (s.params i) (ρ i))
    (fun i => peakAtom (s.params i))

def InLocalWindow (a : Parameters) (ρ : ℝ) (J : ℕ) : Prop :=
  J ∈ feasibleWidths a ∧ |(width a J : ℝ) - a.w| ≤ ((3 : ℕ) : ℝ) * ρ * a.w

noncomputable def Stmt_10_3a : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ (s : Sequence) (ρ : ℕ → ℝ), s.Base → DeviationRegime s → LocalWidthScale s ρ →
      ∀ᶠ i in atTop, ∀ J : ℕ, InLocalWindow (s.params i) (ρ i) J →
        ∀ h : ℝ, 0 ≤ h → h ≤ (s.params i).W →
          let a := s.params i
          (((slice a.n a.d).filter
              (fun X => nearbyClass a 1 J X ∧ h ≤ barrierHeight a J X)).card : ℝ) ≤
            C * Real.exp (-c * h) * peakAtom a / a.ϑ

noncomputable def Stmt_10_3b : Prop :=
  ∀ b : ℝ, 1 ≤ b → ∃ κ : ℝ → ℝ, Tendsto κ atTop (𝓝 0) ∧
    ∀ (s : Sequence) (ρ : ℕ → ℝ), s.Base → DeviationRegime s → LocalWidthScale s ρ →
      ∀ z : ℝ, 1 ≤ z → ∀ ε : ℝ, 0 < ε →
        ∀ᶠ i in atTop, ∀ J : ℕ, InLocalWindow (s.params i) (ρ i) J →
          let a := s.params i
          (((slice a.n a.d).filter
              (fun X => nearbyClass a b J X ∧
                z / a.ϑ ≤ centeredAtWidth a X (width a J))).card : ℝ) ≤
            (κ z + ε) * peakAtom a / a.ϑ

end Window.Recover
