module
-- Extracted from positive-drift-product/Challenge.lean, b69371785baa3823f46c8fb8cc584c3c501b9a66 (Apache 2.0).

public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.CDF

@[expose] public section
open Finset
namespace EF
abbrev PointSet (n : ℕ) := Finset (Fin n)
abbrev Family (n : ℕ) := Finset (PointSet n)
variable {n r : ℕ}

/-- Every choice of one set per row has at least `t` common labels. Choices may repeat. -/
def Cross (t : ℕ) (F : Fin r → Family n) : Prop :=
  ∀ X : Fin r → PointSet n, (∀ i, X i ∈ F i) →
    t ≤ (univ.filter fun x => ∀ i, x ∈ X i).card

/-- All sets missing at most `a` points of `C`. -/
def omissions (C : PointSet n) (a : ℕ) : Family n :=
  univ.filter fun X => (C \ X).card ≤ a

def S {R : Type} [CommSemiring R] (w : R) (m a : ℕ) : R :=
  ∑ j ∈ range (a+1), (m.choose j : R) * w^j

noncomputable section
/-- The product measure of a family with inclusion probability `p`. -/
def μ (p : ℝ) (F : Family n) := ∑ X ∈ F, p^X.card * (1-p)^(n-X.card)
def odds (p : ℝ) := (1-p)/p
/-- The probability of missing at most `a` of `m` labels. -/
def W (p : ℝ) (m a : ℕ) := p^m * S (odds p) m a

end
end EF
noncomputable section
open EF
namespace CrossMany
variable {r n s k : ℕ}

def Valid (p : Fin r → ℝ) := ∀ i, 0 < p i ∧ p i < 1
def score (p : Fin r → ℝ) (F : Fin r → Family n) := ∏ i, μ (p i) (F i)
end CrossMany
end

noncomputable section
open EF CrossMany Finset ProbabilityTheory Filter Topology
namespace Critical

variable {r n k : ℕ}

structure Parameters (p : Fin r → ℝ) : Prop where
  rows : 2 ≤ r
  valid : Valid p
  critical : ∑ i, (1 - p i) = 1

def Mn (p : Fin r → ℝ) (t n : ℕ) : ℝ :=
  sSup {x | ∃ F : Fin r → Family n, Cross t F ∧ score p F = x}

def M (p : Fin r → ℝ) (t : ℕ) : ℝ := ⨆ n : ℕ, Mn p t (n+t)

def Φ (z : ℝ) : ℝ := cdf (gaussianReal 0 1) z
def σ (p : ℝ) := Real.sqrt (p * (1-p))
def normalMass (p c : ℝ) := Φ (c / σ p)
def gaussian (p c : Fin r → ℝ) := ∏ i, normalMass (p i) (c i)
def G (p : Fin r → ℝ) : ℝ :=
  sSup {x | ∃ c : Fin r → ℝ, ∑ i, c i = 0 ∧ gaussian p c = x}

def block (n : ℕ) (a : Fin r → ℕ) : Fin r → Family n :=
  fun i => omissions univ (a i)

def Rounded (p c : Fin r → ℝ) (t : ℕ) (a : ℕ → Fin r → ℕ) : Prop :=
  ∃ C : ℝ, ∀ᶠ m : ℕ in atTop, t ≤ m ∧ ∑ i, a m i = m-t ∧
    ∀ i, |(a m i : ℝ) - (m * (1-p i) + c i * Real.sqrt m)| ≤ C

/-- Theorem 1. The inverse is used only for strictly interior masses. -/
def Large : Prop :=
  ∀ {r t : ℕ} (p : Fin r → ℝ), Parameters p → r ≤ t →
    M p t = G p ∧ Tendsto (Mn p t) atTop (𝓝 (G p)) ∧
    (∀ n, t ≤ n → Mn p t n < G p) ∧
    (∀ n, t ≤ n → ∀ F : Fin r → Family n, Cross t F → 0 < score p F →
      (∀ i, μ (p i) (F i) ∈ Set.Ioo (0 : ℝ) 1) ∧
      ∑ i, σ (p i) * Function.invFun Φ (μ (p i) (F i)) < 0) ∧
    ∃ c : Fin r → ℝ, (∑ i, c i) = 0 ∧ gaussian p c = G p ∧
      (∀ d, (∑ i, d i) = 0 → gaussian p d = G p → d = c) ∧
      (∀ (n : ℕ → ℕ) (F : ∀ j, Fin r → Family (n j)),
        (∀ j, t ≤ n j ∧ Cross t (F j)) →
        Tendsto (fun j => score p (F j)) atTop (𝓝 (G p)) →
        ∀ i, Tendsto (fun j => μ (p i) (F j i)) atTop (𝓝 (normalMass (p i) (c i)))) ∧
      (∃ a, Rounded p c t a) ∧
      ∀ a, Rounded p c t a →
        (∀ᶠ n in atTop, Cross t (block n (a n))) ∧
        Tendsto (fun n => score p (block n (a n))) atTop (𝓝 (G p))

inductive Entry where
  | neg
  | real (c : ℝ)
  | pos

def probability (p : ℝ) : Entry → ℝ
  | .neg => 0
  | .real c => normalMass p c
  | .pos => 1

abbrev Table (r k : ℕ) := Fin r → PointSet k → Entry

def Feasible (t : ℕ) (C : Table r k) : Prop :=
  ∀ A : Fin r → PointSet k, k - (univ.biUnion A).card < t →
    (∃ i, C i (A i) = .neg) ∨
    ∃ c : Fin r → ℝ, (∀ i, C i (A i) = .real (c i)) ∧ (∑ i, c i) ≤ 0

def row (p : ℝ) (C : PointSet k → Entry) :=
  ∑ A : PointSet k, (1-p)^A.card * p^(k-A.card) * probability p (C A)

def value (p : Fin r → ℝ) (C : Table r k) := ∏ i, row (p i) (C i)
def L (p : Fin r → ℝ) (t k : ℕ) : ℝ :=
  sSup {x | ∃ C : Table r k, Feasible t C ∧ value p C = x}

def window (s k : ℕ) (q : ℝ) : ℝ :=
  ⨆ j : ℤ, ∑ a ∈ (range (k+1)).filter (fun a : ℕ => j ≤ (a : ℤ) ∧ (a : ℤ) < j+s),
    (k.choose a : ℝ) * q^a * (1-q)^(k-a)

def error (p : Fin r → ℝ) (k : ℕ) : ℝ := ⨅ i, window (r-1) k (1-p i)

/-- An integer count is at most the floor iff it is at most the real threshold. -/
def accepts (p : ℝ) (r t l a : ℕ) : Entry → Prop
  | .neg => False
  | .real c => (a : ℝ) ≤ l * (1-p) + Real.sqrt l * c - (t : ℝ) / r
  | .pos => True

def head (l : ℕ) (X : PointSet (k+l)) : PointSet k :=
  univ.filter fun j => Fin.castAdd l j ∉ X

def tail (k : ℕ) {l : ℕ} (X : PointSet (k+l)) : PointSet l :=
  univ.filter fun j => Fin.natAdd k j ∉ X

def lift (p : Fin r → ℝ) (t : ℕ) (C : Table r k) (l : ℕ) : Fin r → Family (k+l) := by
  classical
  exact fun i => univ.filter fun X =>
    accepts (p i) r t l (tail k X).card (C i (head l X))

/-- Theorem 2, including attainment of the table maximum and the certified rate. -/
def All : Prop :=
  ∀ {r t : ℕ} (p : Fin r → ℝ), Parameters p → 1 ≤ t →
    Tendsto (Mn p t) atTop (𝓝 (M p t)) ∧ L p t 0 = G p ∧
    Monotone (L p t) ∧ Tendsto (L p t) atTop (𝓝 (M p t)) ∧
    (∃ B : ℝ, 0 < B ∧ ∀ k : ℕ, 0 < k → error p k ≤ B / Real.sqrt k) ∧
    ∀ k : ℕ, L p t k ≤ M p t ∧ M p t ≤ L p t k + error p k ∧
      (∃ C : Table r k, Feasible t C ∧ value p C = L p t k) ∧
      ∀ C : Table r k, Feasible t C →
        (∀ l, Cross t (lift p t C l)) ∧
        (∀ i, Tendsto (fun l => μ (p i) (lift p t C l i)) atTop (𝓝 (row (p i) (C i)))) ∧
        Tendsto (fun l => score p (lift p t C l)) atTop (𝓝 (value p C))


theorem large : Large := by sorry
theorem all : All := by sorry

end Critical
end
