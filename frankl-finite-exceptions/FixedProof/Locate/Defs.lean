module

public import Joined.LastTools.Defs
public import Joined.LastTools.Esymm
public import Joined.LastTools.SteinPair
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Tactic
public import Joined.Last.Defs
public import FixedProof.LastTools.Sample
public import Joined.LastTools.Moments
public import Joined.LastTools.Slice
public import Joined.LastTools.SlicePair

@[expose] public section

/-!
# Definitions for the location theorem

Paper text: `research/earlier work on this problem` §§16, 17. A family of `d`-sets of labels `0, …, n - 1` is given by its indicator.
`E` is the mean over a uniform `d`-set. `PacketComparison` is the statement of Lemma 48 and `DesignAveraging` is (16.7), the first part of
Lemma 49. Both are used as hypotheses.
-/

open Finset
open scoped BigOperators

namespace Locate

variable {n : ℕ}

/-! ## The slice -/

/-- the mean over a uniform `d`-subset of the labels -/
noncomputable def E (d : ℕ) (g : Finset (Fin n) → ℝ) : ℝ := LastTools.smean univ d g

/-- the indicator of a label -/
def one (x : Fin n) (X : Finset (Fin n)) : ℝ := if x ∈ X then 1 else 0

/-- `m_g(x) = E g(X) (1_{x ∈ X} - p)`, the vector `k a` of the paper -/
noncomputable def cen (d : ℕ) (g : Finset (Fin n) → ℝ) (x : Fin n) : ℝ := E d fun X => g X * (one x X - d / n)

/-- the variance factor: `Var c(X) = vf ‖c‖²` for centred `c` -/
noncomputable def vf (n d : ℕ) : ℝ := (d : ℝ) * (n - d) / (n * (n - 1))

/-- `‖Π_{≤1} g‖²`, the squared norm of the projection to constants and linear functions of `X` -/
noncomputable def layerSq (d : ℕ) (g : Finset (Fin n) → ℝ) : ℝ := E d g ^ 2 + (∑ x, cen d g x ^ 2) / vf n d

/-- `H_c = 1_{c(X) ≥ 0}` -/
noncomputable def half (c : Fin n → ℝ) (X : Finset (Fin n)) : ℝ := if 0 ≤ Last.lin c X then 1 else 0

/-- `c` is nondecreasing, has sum zero and norm one, and `|c x| ≤ γ` -/
structure Dir (c : Fin n → ℝ) (γ : ℝ) : Prop where
  mono : Monotone c
  sum : ∑ x, c x = 0
  norm : ∑ x, c x ^ 2 = 1
  le : ∀ x, |c x| ≤ γ

/-! ## Words -/

section words
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}

/-- the mean of `g` over the words with letter `j` at `p` -/
noncomputable def letter (g : (ι → Fin r) → ℝ) (p : ι) (j : Fin r) : ℝ := 𝔼 ω, g (Function.update ω p j)

/-- `‖P₁ g‖²`, the squared norm of the projection to constants plus sums of functions of single letters -/
noncomputable def wordSq (g : (ι → Fin r) → ℝ) : ℝ := (𝔼 ω, g ω) ^ 2 + ∑ p, 𝔼 j, (letter g p j - 𝔼 ω, g ω) ^ 2

/-- the score of a word -/
def score (v : ι → Fin r → ℝ) (ω : ι → Fin r) : ℝ := ∑ p, v p (ω p)

/-- the indicator of a nonnegative score -/
noncomputable def sgn (v : ι → Fin r → ℝ) (ω : ι → Fin r) : ℝ := if 0 ≤ score v ω then 1 else 0

/-- the indicator of a set of words -/
def test (f : Finset (ι → Fin r)) (ω : ι → Fin r) : ℝ := if ω ∈ f then 1 else 0

end words

/-- **Lemma 48** (packet comparison), as a statement. `o p` orders the letters of the packet `p`, compatibly with the scores. -/
def PacketComparison (r : ℕ) : Prop :=
  ∃ δr : ℝ, 0 < δr ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δr → ∃ C c' : ℝ, 0 < C ∧ 0 < c' ∧
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (v : ι → Fin r → ℝ) (o : ι → Fin r → ℕ) (τ : ℝ) (f : Fin r → Finset (ι → Fin r)),
      (∀ p, ∑ j, v p j = 0) → ∑ p, (∑ j, v p j ^ 2) / r = 1 → (∀ p j, |v p j| ≤ τ) →
      (∀ p, Function.Injective (o p)) → (∀ p j j', o p j ≤ o p j' → v p j ≤ v p j') →
      (∀ i, ∀ ω ∈ f i, ∀ p j, o p (ω p) ≤ o p j → Function.update ω p j ∈ f i) →
      (∀ i ω, (score v ω < -δ → ω ∉ f i) ∧ (((r : ℝ) - 1) * δ < score v ω → ω ∈ f i)) →
      (∀ X : Fin r → ι → Fin r, (∀ p, Function.Bijective fun i => X i p) → ¬ ∀ i, X i ∈ f i) →
      (𝔼 i, 𝔼 ω, (test (f i) ω - sgn v ω)) + c' * 𝔼 i, 𝔼 ω, |test (f i) ω - sgn v ω| * |score v ω| ≤
        C * τ + C * 𝔼 i, wordSq fun ω => test (f i) ω - sgn v ω

/-! ## Designs -/

/-- the positions of a row: the fixed positions `S₀` and one position of every packet -/
def row {ι : Type*} [Fintype ι] {r : ℕ} (S₀ : Finset (Fin n)) (pk : ι × Fin r ↪ Fin n) (ω : ι → Fin r) : Finset (Fin n) :=
  S₀ ∪ univ.image fun p => pk (p, ω p)

/-- **Lemma 49**, (16.7), as a statement. A design is a uniform permutation `σ` of the labels applied to fixed positions: `S₀`, packets
`pk`, and `s = n - r |ι|` positions outside the packets. The row is a `d`-set, `d = |S₀| + |ι|`. -/
def DesignAveraging (r : ℕ) : Prop :=
  ∀ p₀ : ℝ, 0 < p₀ → ∃ C : ℝ, 0 < C ∧ ∀ (n d : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] (S₀ : Finset (Fin n))
    (pk : ι × Fin r ↪ Fin n), (∀ q, pk q ∉ S₀) → S₀.card + Fintype.card ι = d →
    p₀ ≤ (d : ℝ) / n → (d : ℝ) / n ≤ 1 - p₀ → ∀ g : Finset (Fin n) → ℝ,
    (𝔼 σ : Equiv.Perm (Fin n), wordSq fun ω => g ((row S₀ pk ω).image σ)) ≤
        layerSq d g + C * (((n : ℝ) - r * Fintype.card ι + 1) / n) * E d (fun X => g X ^ 2) ∧
    (𝔼 σ : Equiv.Perm (Fin n), (𝔼 ω : ι → Fin r, g ((row S₀ pk ω).image σ)) ^ 2) ≤
        E d g ^ 2 + C * (((n : ℝ) - r * Fintype.card ι + 1) / n) * E d (fun X => g X ^ 2)

/-! ## Checks -/

example : row (r := 2) ({0} : Finset (Fin 3)) (⟨fun q : Fin 1 × Fin 2 => if q.2 = 0 then 1 else 2, by decide⟩) (fun _ => 1) = {0, 2} := by
  decide

end Locate
