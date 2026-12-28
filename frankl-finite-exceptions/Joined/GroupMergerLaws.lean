module

public import Joined.PairCutoffLaws

@[expose] public section

open Finset Filter Window
open scoped Topology

namespace WindowRanks

structure GroupRankTests {a : Parameters} (b : Split a) (rows M : ℕ) where
  count : ℕ
  weight : Fin count → ℝ
  test : Fin count → ℤ → Row a.n → Bool

def GroupRankTests.low {a : Parameters} {b : Split a} {rows M : ℕ}
    (_D : GroupRankTests b rows M) : ℤ :=
  -((rows * M : ℕ) : ℤ)

def GroupRankTests.high {a : Parameters} {b : Split a} {rows M : ℕ}
    (_D : GroupRankTests b rows M) : ℤ :=
  ((rows * M : ℕ) : ℤ)

abbrev FullPartOrders {a : Parameters} (b : Split a) :=
  AggregateOrders (initialSegment a.n b.m) (univ : Row a.n)

noncomputable def GroupRankTests.row {a : Parameters} {b : Split a} {rows M : ℕ}
    (_D : GroupRankTests b rows M) (o : FullPartOrders b) (startI startO : ℕ) (j : ℤ) : Row a.n :=
  aggregateSegment (initialSegment a.n b.m) univ o startI
    (((rows * b.K : ℕ) : ℤ) + j).toNat startO (((rows * b.g : ℕ) : ℤ) - j).toNat

def GroupRankTests.pass {a : Parameters} {b : Split a} {rows M : ℕ}
    (D : GroupRankTests b rows M) (u : Fin D.count) (j : ℤ) (X : Row a.n) : Prop :=
  j ≤ D.low ∨ (j ≤ D.high ∧ D.test u j X = true)

noncomputable def GroupRankTests.stop {a : Parameters} {b : Split a} {rows M : ℕ}
    (D : GroupRankTests b rows M) (o : FullPartOrders b) (startI startO : ℕ) (u : Fin D.count) : ℤ :=
  clippedCutoff D.low D.high fun j => D.pass u j (D.row o startI startO j)

def GroupRankTests.Valid {a : Parameters} {b : Split a} {rows M : ℕ}
    (D : GroupRankTests b rows M) : Prop :=
  (∀ i, 0 ≤ D.weight i) ∧ (∑ i, D.weight i) = 1 ∧ rows > 0 ∧
    ∀ u j, ShiftedTest (d := rows * a.d) (fun X => if D.test u j X then 1 else 0)

def startInside {a : Parameters} (b : Split a) (rows : ℕ) (i : ℤ) : ℕ :=
  (((rows * b.K : ℕ) : ℤ) + i).toNat

def startOutside {a : Parameters} (b : Split a) (rows : ℕ) (i : ℤ) : ℕ :=
  (((rows * b.g : ℕ) : ℤ) - i).toNat

noncomputable def groupMean {a : Parameters} {b : Split a} {rows M : ℕ}
    (D : GroupRankTests b rows M) (f : ℤ → ℝ) : ℝ :=
  expectation univ fun o : FullPartOrders b =>
    ∑ u, D.weight u * f (D.stop o 0 0 u)

noncomputable def mergedMean {a : Parameters} {b : Split a} {rows₁ rows₂ M : ℕ}
    (D : GroupRankTests b rows₁ M) (E : GroupRankTests b rows₂ M) (f : ℤ → ℝ) : ℝ :=
  expectation univ fun o : FullPartOrders b =>
    ∑ u, ∑ v,
      let i := D.stop o 0 0 u
      let j := E.stop o (startInside b rows₁ i) (startOutside b rows₁ i) v
      D.weight u * E.weight v * f (i + j)

noncomputable def independentGroupMean {a : Parameters} {b : Split a} {rows₁ rows₂ M : ℕ}
    (D : GroupRankTests b rows₁ M) (E : GroupRankTests b rows₂ M) (f : ℤ → ℝ) : ℝ :=
  groupMean D fun i => groupMean E fun j => f (i+j)

noncomputable def groupSurvival {a : Parameters} {b : Split a} {rows M : ℕ}
    (D : GroupRankTests b rows M) (i : ℤ) : ℝ :=
  groupMean D (fun j => if i ≤ j then 1 else 0)

open Classical in
/-- Joint passing at i and j, either disjoint or with the second
group starting at the earlier position of the first group. -/
noncomputable def groupJoint {a : Parameters} {b : Split a} {rows₁ rows₂ M : ℕ}
    (D : GroupRankTests b rows₁ M) (E : GroupRankTests b rows₂ M)
    (earlier : Bool) (i j : ℤ) : ℝ :=
  let start := if earlier && D.low < i then i - 1 else i
  expectation univ fun o : FullPartOrders b =>
    ∑ u, ∑ v, D.weight u * E.weight v *
      (if D.pass u i (D.row o 0 0 i) ∧
          E.pass v j (E.row o (startInside b rows₁ start) (startOutside b rows₁ start) j) then 1 else 0)

noncomputable def centeredCutoffMoment (E : (ℤ → ℝ) → ℝ) (h : ℝ) : ℝ :=
  E fun j => |(j : ℝ) - E (fun i => (i : ℝ))|^h

noncomputable def cutoffEnergy (E : (ℤ → ℝ) → ℝ) (h c : ℝ) : ℝ :=
  centeredCutoffMoment E ((2 : ℕ) : ℝ) + c * (centeredCutoffMoment E h)^(((2 : ℕ) : ℝ) / h)

/-- The outstanding §14.1 input. A, B, and AB are expectation
operators of the first child, fixed-start second child, and actual
split cutoff. The positive constants C and c are uniform in these
laws in the §13 setting. This proposition does not assert the input. -/
def SplitLawMomentBounds (A B AB : (ℝ → ℝ) → ℝ) (h τ m d ρ R' C c : ℝ) : Prop :=
  let mean (E : (ℝ → ℝ) → ℝ) := E id
  let variance (E : (ℝ → ℝ) → ℝ) := E fun x => (x - mean E)^2
  let scale (E : (ℝ → ℝ) → ℝ) := (E fun x => |x - mean E|^h)^(1 / h)
  let ε₀ := Real.exp (-c * m * d)
  |mean AB - mean A - mean B| ≤ C * (τ / m) * scale A * scale B + ε₀ ∧
  variance AB ≤ (1 + C * Real.sqrt ρ + C * τ * R') * (variance A + variance B) + ε₀ ∧
  (scale AB)^2 ≤ (1 + C * Real.sqrt ρ + C * (τ * R')^(2 / h)) *
    ((scale A)^2 + (scale B)^2) + C * (variance A + variance B) + ε₀

structure GroupMergerSequence where
  s : Sequence
  K : ℕ → ℕ
  M : ℕ → ℕ
  rows₁ : ℕ → ℕ
  rows₂ : ℕ → ℕ
  first : (i : ℕ) → GroupRankTests (Split.pure (s.params i) (K i)) (rows₁ i) (M i)
  second : (i : ℕ) → GroupRankTests (Split.pure (s.params i) (K i)) (rows₂ i) (M i)

def GroupMergerSequence.Valid (G : GroupMergerSequence) (c₁ : ℝ) : Prop :=
  G.s.Base ∧ PureWidths G.s G.K ∧ AssumptionA G.s G.K c₁ ∧
  LittleO (fun i => (G.M i : ℝ)) (fun i => (Split.pure (G.s.params i) (G.K i)).P) ∧
  ∀ᶠ i in atTop,
    let b := Split.pure (G.s.params i) (G.K i)
    let D := G.first i
    let E := G.second i
    D.Valid ∧ E.Valid ∧
    (∀ z ∈ Icc D.low D.high, ∀ w ∈ Icc E.low E.high,
      0 ≤ ((G.rows₁ i * b.K : ℕ) : ℤ) + z ∧ 0 ≤ ((G.rows₁ i * b.g : ℕ) : ℤ) - z ∧
      0 ≤ ((G.rows₂ i * b.K : ℕ) : ℤ) + w ∧ 0 ≤ ((G.rows₂ i * b.g : ℕ) : ℤ) - w ∧
      ((G.rows₁ i * b.K + G.rows₂ i * b.K : ℕ) : ℤ) + z + w ≤ b.m ∧
      ((G.rows₁ i * b.g + G.rows₂ i * b.g : ℕ) : ℤ) - z - w ≤ b.N) ∧
    (∀ o u j k, D.low ≤ j → j ≤ k → k ≤ D.high →
      D.pass u k (D.row o 0 0 k) → D.pass u j (D.row o 0 0 j)) ∧
    (∀ o v z j k, z ∈ Icc D.low D.high → E.low ≤ j → j ≤ k → k ≤ E.high →
      E.pass v k (E.row o (startInside b (G.rows₁ i) z) (startOutside b (G.rows₁ i) z) k) →
      E.pass v j (E.row o (startInside b (G.rows₁ i) z) (startOutside b (G.rows₁ i) z) j))

/-- The range on the actual inside sizes in the one-overlap estimate
of §2.9. The finite merger identity only needs feasibility. -/
def GroupMergerSequence.InsideOverlapRange (G : GroupMergerSequence) : Prop :=
  ∀ᶠ i in atTop,
    let b := Split.pure (G.s.params i) (G.K i)
    let D := G.first i
    let E := G.second i
    ∀ z ∈ Icc D.low D.high, ∀ w ∈ Icc E.low E.high,
      let A := ((G.rows₁ i * b.K : ℕ) : ℤ) + z
      let B := ((G.rows₂ i * b.K : ℕ) : ℤ) + w
      A ≤ 6 * B ∧ B ≤ 6 * A ∧ 5 * (A + B) ≤ 4 * (b.m : ℤ)

/-- The finite identity and asymptotic mean and moment comparisons
of the group merger in §24.2. The adjacent cap and two-trial gain
are expressed by their finite theorems. -/
def Stmt_24_2 (c₁ : ℝ) : Prop :=
  ∃ p₀ : ℝ, ((2 : ℕ) : ℝ) < p₀ ∧
    ∀ h : ℝ, ((2 : ℕ) : ℝ) < h → h < min p₀ ((3 : ℕ) : ℝ) → ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ G : GroupMergerSequence, G.Valid c₁ → G.InsideOverlapRange →
        ∀ᶠ i in atTop,
          let D := G.first i
          let E := G.second i
          let A := groupMean D
          let B := groupMean E
          let AB := mergedMean D E
          let Q := Icc D.low D.high ×ˢ Icc E.low E.high
          (∀ φ : ℤ → ℝ,
            let Δ (x : ℤ) := φ x - φ (x-1)
            AB φ - independentGroupMean D E φ =
              (∑ z ∈ Q, (Δ (z.1 + z.2) - Δ (z.1 + z.2 - 1)) *
                (groupJoint D E false z.1 z.2 - groupSurvival D z.1 * groupSurvival E z.2)) +
              ∑ z ∈ Q, Δ (z.1 + z.2 - 1) *
                (groupJoint D E false z.1 z.2 - groupJoint D E true z.1 z.2)) ∧
          |AB (fun j => (j : ℝ)) - A (fun j => (j : ℝ)) - B (fun j => (j : ℝ))| ≤
            C * (centeredCutoffMoment A h)^(1 / h) * (centeredCutoffMoment B h)^(1 / h) /
              (((G.rows₁ i + G.rows₂ i : ℕ) : ℝ) * G.K i) ∧
          cutoffEnergy AB h c ≤ (((13 : ℕ) : ℝ) / ((10 : ℕ) : ℝ)) * (cutoffEnergy A h c + cutoffEnergy B h c)

end WindowRanks
