module

public import Joined.PairCutoffLaws

@[expose] public section

open Finset Filter Window
open scoped Topology

namespace WindowRanks

inductive HiddenFieldMode
  | contains
  | avoids
  deriving DecidableEq

/-- A field is evaluated on the uniform hidden slice satisfying
containment of, or disjointness from, the observation. -/
structure HiddenField (a : Parameters) where
  mode : HiddenFieldMode
  insideSize : ℕ
  outsideSize : ℕ
  test : Row a.n → ℝ
  center : ℝ

def HiddenField.rows {a : Parameters} (v : Split a) (F : HiddenField a) : Family a.n :=
  (slice a.n (F.insideSize + F.outsideSize)).filter
    fun X => prefixCount v.m X = F.insideSize

open Classical in
noncomputable def HiddenField.conditionalRows {a : Parameters} (v : Split a) (F : HiddenField a)
    (x : Row a.n) : Family a.n :=
  HiddenFieldMode.rec ((F.rows v).filter (x ⊆ ·)) ((F.rows v).filter (Disjoint x)) F.mode

noncomputable def HiddenField.value {a : Parameters} (v : Split a) (F : HiddenField a)
    (x : Row a.n) : ℝ :=
  expectation (F.conditionalRows v x) F.test

noncomputable def HiddenField.deviation {a : Parameters} (v : Split a) (F : HiddenField a) : ℝ :=
  Real.sqrt (expectation (F.rows v) fun X => (F.test X - F.center)^2)

structure RoundingFieldSequence (D : PairCutoffSequence) where
  count : ℕ → ℕ
  field : (i : ℕ) → Fin (count i) → HiddenField (D.s.params i)
  constant : ℕ → ℝ

noncomputable def RoundingFieldSequence.value {D : PairCutoffSequence}
    (F : RoundingFieldSequence D) (i : ℕ) (x : Row (D.s.params i).n) : ℝ :=
  F.constant i + ∑ j, (F.field i j).value (Split.pure (D.s.params i) (D.K i)) x

/-- Uniform field complexity and hidden populations in the rectangle.
For each part the unobserved margin must be proportional to its own
central size. For avoidance this is the room left after both sets. -/
def RoundingFieldSequence.Valid {D : PairCutoffSequence} (F : RoundingFieldSequence D)
    (S R : ℕ → ℝ) : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ i in atTop,
    let v := Split.pure (D.s.params i) (D.K i)
    (F.count i : ℝ) ≤ C * R i ∧
    (∑ j, (F.field i j).deviation v) ≤ C * S i ∧
    ∀ j : Fin (F.count i),
      let g := F.field i j
      (∀ A, |g.test A| ≤ 1) ∧
      c * (D.K i : ℝ) ≤ g.insideSize ∧ c * (D.K i : ℝ) ≤ g.outsideSize ∧
      ∀ x : Row (D.s.params i).n,
        |(prefixCount v.m x : ℝ) - D.K i| ≤ R i →
        |((x.card - prefixCount v.m x : ℕ) : ℝ) - v.g| ≤ R i →
        (g.conditionalRows v x).Nonempty ∧
        match g.mode with
        | .contains =>
            c * (D.K i : ℝ) ≤ (g.insideSize : ℝ) - prefixCount v.m x ∧
            c * (v.g : ℝ) ≤ (g.outsideSize : ℝ) - (x.card - prefixCount v.m x : ℕ)
        | .avoids =>
            c * (D.K i : ℝ) ≤ (v.m : ℝ) - prefixCount v.m x - g.insideSize ∧
            c * (v.g : ℝ) ≤ (v.N : ℝ) - (x.card - prefixCount v.m x : ℕ) - g.outsideSize

/-- Section 24.4 in finite probability form. Convergence in
probability is a separate limit for each positive threshold. -/
def Stmt_24_4 (c₁ : ℝ) : Prop :=
  ∀ (D : PairCutoffSequence) (F : RoundingFieldSequence D) (S R β : ℕ → ℝ),
    D.Valid c₁ → F.Valid S R →
    (∀ᶠ i in atTop, CenteredOnParts (Split.pure (D.s.params i) (D.K i)) (D.coeff i)) →
    (∀ᶠ i in atTop, 1 ≤ S i ∧ S i ≤ R i) →
    LittleO R (fun i => (Split.pure (D.s.params i) (D.K i)).P) →
    (∀ᶠ i in atTop, ∀ o u, |((D.tests i).cutoff o u : ℝ)| ≤ R i) →
    (∀ ε : ℝ, 0 < ε →
      Tendsto (fun i => (D.tests i).average (fun o u =>
        let t := (D.tests i).cutoff o u
        if ε < |(t : ℝ) - F.value i ((chainOfOrders o).row t)| then 1 else 0))
        atTop (𝓝 0)) →
    (∀ ε : ℝ, 0 < ε → ∃ A : ℝ, 0 < A ∧ ∀ᶠ i in atTop,
      (D.tests i).average (fun o u =>
        if A * S i < |((D.tests i).cutoff o u : ℝ)| then 1 else 0) ≤ ε) →
    LittleO (fun i => (D.tests i).average (fun o _ =>
      (F.value i ((chainOfOrders o).row 0) - β i - score (D.coeff i) ((chainOfOrders o).row 0))^2))
      (fun i => (S i)^2) →
    BigO (fun i => ∑ x, (D.coeff i x)^2) (fun i => (D.s.params i).r * (S i)^2) →
    LittleO (fun i => ∑ x, (D.coeff i x - (round (D.coeff i x) : ℤ))^2)
      (fun i => (D.s.params i).r * (S i)^2)

end WindowRanks
