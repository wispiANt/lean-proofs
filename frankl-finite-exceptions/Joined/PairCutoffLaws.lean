module

public import Joined.RankStatements

@[expose] public section

open Finset Filter Window
open scoped Topology

namespace WindowRanks

/-- Finite private randomness for a nested cutoff. Real-valued
passing probabilities on the finite rank domain can be represented
by the intervals between their thresholds. -/
structure PrivateRankTests {a : Parameters} (b : Split a) (M : ℕ) (L : ℤ) where
  count : ℕ
  weight : Fin count → ℝ
  test : Fin count → ℤ → Row a.n → Bool

def PrivateRankTests.Valid {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) : Prop :=
  (∀ i, 0 ≤ f.weight i) ∧ (∑ i, f.weight i) = 1 ∧
    ∀ i, RankTests b M L (fun j X => if f.test i j X then 1 else 0)

open Classical in
theorem clippedCutoff_nonempty (lo hi : ℤ) (pass : ℤ → Prop) :
    (insert lo ((Ioc lo hi).filter pass)).Nonempty :=
  ⟨lo, mem_insert_self _ _⟩

open Classical in
/-- The last successful rank, with the lower endpoint included. -/
noncomputable def clippedCutoff (lo hi : ℤ) (pass : ℤ → Prop) : ℤ :=
  (insert lo ((Ioc lo hi).filter pass)).max' (clippedCutoff_nonempty lo hi pass)

noncomputable def PrivateRankTests.cutoff {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (o : ChainOrders b) (u : Fin f.count) : ℤ :=
  clippedCutoff (-(M : ℤ)) L (fun j => f.test u j ((chainOfOrders o).row j) = true)

noncomputable def PrivateRankTests.average {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (T : ChainOrders b → Fin f.count → ℝ) : ℝ :=
  expectation univ fun o : ChainOrders b => ∑ u, f.weight u * T o u

def PrivateRankTests.Projected {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (μ : ℝ) (c : Fin a.n → ℝ) : Prop :=
  CenteredOnParts b c ∧
  let R (o : ChainOrders b) u :=
    (f.cutoff o u : ℝ) - μ - score c ((chainOfOrders o).row 0)
  f.average R = 0 ∧
    ∀ d, CenteredOnParts b d →
      f.average (fun o u => R o u * score d ((chainOfOrders o).row 0)) = 0

def orderedSegment {m n : ℕ} (e : Fin m ↪ Fin n) (o : Equiv.Perm (Fin m))
    (start count : ℕ) : Row n :=
  (univ.filter fun x : Fin m => start ≤ x.val ∧ x.val < start + count).map
    (o.toEmbedding.trans e)

abbrev AggregateOrders {n : ℕ} (I A : Row n) :=
  Equiv.Perm (Fin (A ∩ I).card) × Equiv.Perm (Fin (A \ I).card)

/-- A row on the aggregate, read immediately after the previous
inside and outside groups in the two independent orders. -/
noncomputable def aggregateSegment {n : ℕ} (I A : Row n) (o : AggregateOrders I A)
    (i₀ i₁ j₀ j₁ : ℕ) : Row n :=
  orderedSegment ((A ∩ I).orderEmbOfFin rfl).toEmbedding o.1 i₀ i₁ ∪
    orderedSegment ((A \ I).orderEmbOfFin rfl).toEmbedding o.2 j₀ j₁

noncomputable def aggregatePrefix {a : Parameters} (b : Split a) (A : Row a.n)
    (o : AggregateOrders (initialSegment a.n b.m) A) (i : ℤ) : Row a.n :=
  aggregateSegment (initialSegment a.n b.m) A o 0 ((b.K : ℤ) + i).toNat
    0 ((b.g : ℤ) - i).toNat

noncomputable def aggregateRemainder {a : Parameters} (b : Split a) (A : Row a.n)
    (o : AggregateOrders (initialSegment a.n b.m) A) (i j : ℤ) : Row a.n :=
  aggregateSegment (initialSegment a.n b.m) A o
    ((b.K : ℤ) + i).toNat ((b.K : ℤ) + j).toNat
    ((b.g : ℤ) - i).toNat ((b.g : ℤ) - j).toNat

/-- H_z reads the first cutoff only within the feasible split interval
of the frozen aggregate. Failure throughout that interval is recorded
by a sentinel immediately below it. The independent private choices
are averaged. The restriction is adapted from earlier work on this problem. -/
noncomputable def aggregateTrialPass {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (z : ℤ) (A : Row a.n) : ℝ :=
  expectation univ fun o : AggregateOrders (initialSegment a.n b.m) A =>
    ∑ u, ∑ v,
      let lo := max (-(M : ℤ)) (z - L)
      let hi := min L (z + M)
      let i := clippedCutoff (lo - 1) hi
        (fun j => j = -(M : ℤ) ∨ f.test u j (aggregatePrefix b A o j) = true)
      f.weight u * f.weight v *
        (if i < lo then 0
          else if z - i ≤ -(M : ℤ) then 1
          else if f.test v (z - i) (aggregateRemainder b A o i (z - i)) then 1 else 0)

def aggregateRank {a : Parameters} (b : Split a) (z : ℤ) : Family a.n :=
  (slice a.n (a.d + a.d)).filter fun X => (prefixCount b.m X : ℤ) = 2 * (b.K : ℤ) + z

def centralDisjointOrders {a : Parameters} (b : Split a) :
    Finset (ChainOrders b × ChainOrders b) :=
  univ.filter fun o => Disjoint ((chainOfOrders o.1).row 0) ((chainOfOrders o.2).row 0)

/-- Conditional aggregate law at z. In the growing part the aggregate
contains the central aggregate, and in the shrinking part it is a subset. -/
def aggregateExtensions {a : Parameters} (b : Split a) (S : Row a.n) (z : ℤ) : Family a.n :=
  let I := initialSegment a.n b.m
  (aggregateRank b z).filter fun A => if 0 ≤ z then
    S ∩ I ⊆ A ∩ I ∧ A \ I ⊆ S \ I
  else A ∩ I ⊆ S ∩ I ∧ S \ I ⊆ A \ I

noncomputable def mergerGain {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) : ℝ :=
  ∑ z ∈ Ioc (-((M + M : ℕ) : ℤ)) (L + L),
    expectation (aggregateRank b z) fun A =>
      aggregateTrialPass f z A * (1 - aggregateTrialPass f z A)

noncomputable def aggregateTerm {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (z : ℤ) (A : Row a.n) : ℝ :=
  aggregateTrialPass f z A - (if z ≤ 0 then 1 else 0)

/-- The squared error E(X+Y-B)^2 in §24.3. Given the central
aggregate, the extensions for distinct z are independent and private.
Their conditional variance therefore adds, as recorded in the second sum. -/
noncomputable def pairAggregateError {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) : ℝ :=
  expectation (centralDisjointOrders b) fun o =>
    let S := (chainOfOrders o.1).row 0 ∪ (chainOfOrders o.2).row 0
    let R := Ioc (-((M + M : ℕ) : ℤ)) (max 0 (L + L))
    let mean (z : ℤ) := expectation (aggregateExtensions b S z) (aggregateTerm f z)
    let e := ∑ u, ∑ v,
      (f.weight u * f.weight v) * ((f.cutoff o.1 u : ℝ) + (f.cutoff o.2 v : ℝ) - (∑ z ∈ R, mean z))^2
    e + ∑ z ∈ R,
      expectation (aggregateExtensions b S z) (fun A => (aggregateTerm f z A - mean z)^2)

/-- Data of the short-cutoff setting, with the original pure widths
and balance assumptions of Part E. -/
structure PairCutoffSequence where
  s : Sequence
  K : ℕ → ℕ
  M : ℕ → ℕ
  L : ℕ → ℤ
  tests : (i : ℕ) → PrivateRankTests (Split.pure (s.params i) (K i)) (M i) (L i)
  mean : ℕ → ℝ
  coeff : (i : ℕ) → Fin (s.params i).n → ℝ

def PairCutoffSequence.Valid (D : PairCutoffSequence) (c₁ : ℝ) : Prop :=
  D.s.Base ∧ PureWidths D.s D.K ∧ AssumptionA D.s D.K c₁ ∧
    LittleO (fun i => (D.M i : ℝ)) (fun i => (Split.pure (D.s.params i) (D.K i)).P) ∧
    ∀ᶠ i in atTop, (D.tests i).Valid

def PairCutoffSequence.Projected (D : PairCutoffSequence) : Prop :=
  ∀ᶠ i in atTop, (D.tests i).Projected (D.mean i) (D.coeff i)

noncomputable def PairCutoffSequence.residual (D : PairCutoffSequence) (i : ℕ)
    (o : ChainOrders (Split.pure (D.s.params i) (D.K i))) (v : Fin (D.tests i).count) : ℝ :=
  ((D.tests i).cutoff o v : ℝ) - D.mean i - score (D.coeff i) ((chainOfOrders o).row 0)

noncomputable def PairCutoffSequence.gain (D : PairCutoffSequence) (i : ℕ) : ℝ :=
  mergerGain (D.tests i)

/-- The finite second-moment conclusion of §24.3. -/
def Stmt_24_3 (c₁ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ D : PairCutoffSequence, D.Valid c₁ → D.Projected →
    ∀ᶠ i in atTop,
      pairAggregateError (D.tests i) + (D.tests i).average (fun o u => D.residual i o u ^ 2) ≤
        C * (D.M i : ℝ) * (D.gain i + (D.M i : ℝ)^2 / D.K i)

/-- The rounded projection conclusion of §24.5. -/
def Stmt_24_5 (c₁ : ℝ) : Prop :=
  ∀ (D : PairCutoffSequence) (S : ℕ → ℝ), D.Valid c₁ → D.Projected →
    (∀ᶠ i in atTop, 1 ≤ S i) →
    LittleO S (fun i => (Split.pure (D.s.params i) (D.K i)).P) →
    BigO (fun i => (D.tests i).average (fun o u => |((D.tests i).cutoff o u : ℝ)|^12))
      (fun i => (S i)^12) →
    Tendsto (fun i => D.gain i + (D.M i : ℝ)^2 / D.K i) atTop (𝓝 0) →
    LittleO (fun i => (D.tests i).average (fun o u => D.residual i o u ^ 2))
      (fun i => (S i)^2) →
    LittleO (fun i => ∑ x, (D.coeff i x - (round (D.coeff i x) : ℤ))^2)
      (fun i => (D.s.params i).r * (S i)^2)

end WindowRanks
