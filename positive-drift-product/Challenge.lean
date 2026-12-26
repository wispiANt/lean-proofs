module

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

@[expose] public section

/-!
# Maximum products for cross-intersecting families with positive drift

Row `i` is a family of subsets of `Fin n`, measured by including each label independently with
probability `p i`. The rows are `r`-cross `t`-intersecting if every choice of one set per row has
at least `t` common labels. The statements concern the largest product of the row measures when
`∑ i, (1 - p i) > 1`.

The primitives in the namespaces `EF` and `Unequal` are those of the public packages
`erdos-frankl-cross` and `unequal-bias`.
-/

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

namespace Unequal
open EF
noncomputable section
variable {n r : ℕ}

/-- A block size `m` in `[t,n]` with row caps of total `m-t`. Caps need not be balanced. -/
def data (r n t : ℕ) : Finset (ℕ × (Fin r → ℕ)) :=
  (Icc t n).biUnion fun m => (piAntidiag univ (m-t)).image fun a => (m,a)

/-- Product of the row measures of the model with block size `d.1` and caps `d.2`. -/
def value (p : Fin r → ℝ) (d : ℕ × (Fin r → ℕ)) : ℝ := ∏ i, W (p i) d.1 (d.2 i)

/-- Row `i` consists of all sets omitting at most `d.2 i` points of one common `d.1`-set. -/
def Model (d : ℕ × (Fin r → ℕ)) (F : Fin r → Family n) : Prop :=
  ∃ C : PointSet n, C.card = d.1 ∧ ∀ i, F i = omissions C (d.2 i)

/-- The maximum over blocks is the maximum over all cross `t`-intersecting tuples, is attained,
and is attained only by the maximizing blocks. -/
def Result (p : Fin r → ℝ) (n t : ℕ) : Prop :=
  ∃ M : ℝ, (∀ d ∈ data r n t, value p d ≤ M) ∧ (∃ d ∈ data r n t, value p d = M) ∧
    (∃ F : Fin r → Family n, Cross t F ∧ ∏ i, μ (p i) (F i) = M) ∧
    ∀ F : Fin r → Family n, Cross t F → ∏ i, μ (p i) (F i) ≤ M ∧
      (∏ i, μ (p i) (F i) = M ↔ ∃ d ∈ data r n t, value p d = M ∧ Model d F)

end
end Unequal

noncomputable section
open EF Unequal
namespace CrossMany
variable {r n s k : ℕ}

def Valid (p : Fin r → ℝ) := ∀ i, 0 < p i ∧ p i < 1
/-- The mean number of rows omitting a label, minus one. -/
def drift (p : Fin r → ℝ) := (∑ i, (1-p i)) - 1
def H (r : ℕ) (ε : ℝ) : ℕ := ⌈100 * (r : ℝ)^5 / min ε 1 ^ 2⌉₊
def score (p : Fin r → ℝ) (F : Fin r → Family n) := ∏ i, μ (p i) (F i)
/-- A cross `t`-intersecting tuple of largest product. -/
def Best (p : Fin r → ℝ) (t : ℕ) (F : Fin r → Family n) :=
  Cross t F ∧ ∀ G : Fin r → Family n, Cross t G → score p G ≤ score p F
/-- The labels whose insertion can change membership in some row. -/
def support (F : Fin r → Family n) : PointSet n := by
  classical
  exact univ.filter fun x => ∃ i X, ¬ (X ∈ F i ↔ insert x X ∈ F i)
def IsBlock (t : ℕ) (F : Fin r → Family n) :=
  ∃ d ∈ data r n t, Model d F

/-- Support bounds for every maximizer, and the block formula with all equality cases once
`t ≥ H^100`. -/
def TheoremOne : Prop :=
  ∀ (r n t : ℕ), 2 ≤ r → 1 ≤ t → t ≤ n → ∀ ε : ℝ, 0 < ε →
  ∀ p : Fin r → ℝ, Valid p → ε ≤ drift p →
    (∀ F : Fin r → Family n, Best p t F →
      (support F).card ≤ H r ε * max (H r ε ^ 5) (H r ε * t) ∧
      (¬ IsBlock t F → (support F).card ≤ H r ε ^ 102)) ∧
    (H r ε ^ 100 ≤ t → Result p n t)

/-- A table entry on `s` labels, written in terms of omitted sets. All rows but the last are
nonempty downsets. The last row is the largest one compatible with them. -/
def Entry (b : ℕ) (A : Fin r → Family s) :=
  (∀ i, (A i).Nonempty) ∧
  (∀ i : Fin r, i.val + 1 < r → ∀ X ∈ A i, ∀ Y ⊆ X, Y ∈ A i) ∧
  ∀ i : Fin r, i.val + 1 = r → ∀ X : PointSet s, X ∈ A i ↔
    ∀ Y : Fin r → PointSet s, Y i = X → (∀ j, j ≠ i → Y j ∈ A j) →
      (univ.biUnion Y).card ≤ s-b

def tableValue (p : Fin r → ℝ) (A : Fin r → Family s) :=
  ∏ i, ∑ X ∈ A i, (1-p i)^X.card * p i^(s-X.card)
/-- `F` is a block of value `v`, or an entry of value `v` on at most `L` labels, placed in
`Fin n` by one common injection with all other labels free. -/
def Listed (p : Fin r → ℝ) (t L : ℕ) (F : Fin r → Family n) (v : ℝ) :=
  (∃ d ∈ data r n t, Model d F ∧ value p d = v) ∨
  ∃ s, t ≤ s ∧ s ≤ min n L ∧ ∃ A : Fin r → Family s, Entry t A ∧
    tableValue p A = v ∧ ∃ e : Fin s ↪ Fin n, ∀ i X,
      X ∈ F i ↔ (univ.filter fun x => e x ∉ X) ∈ A i
/-- The maximum is the largest listed value, and the maximizers are exactly the listed tuples
of that value. The bound on the number of labels of an entry depends only on `r` and `ε`. -/
def Formula : Prop :=
  ∀ (r n t : ℕ), 2 ≤ r → 1 ≤ t → t ≤ n → ∀ ε : ℝ, 0 < ε →
  ∀ p : Fin r → ℝ, Valid p → ε ≤ drift p →
    let L := H r ε ^ 102
    (∀ F : Fin r → Family n, ∀ v, Listed p t L F v → Cross t F ∧ score p F = v) ∧
    ∃ M : ℝ, (∃ F : Fin r → Family n, Listed p t L F M) ∧
      ∀ F : Fin r → Family n, (Cross t F → score p F ≤ M) ∧ (Best p t F ↔ Listed p t L F M)

def Root (p : Fin r → ℝ) (θ : ℝ) :=
  0 < θ ∧ θ < 1 ∧ (∏ i, (p i + (1-p i)*θ)) = θ
def rate (p θ : ℝ) := (1-p)*θ/(p+(1-p)*θ)
def B (p : Fin r → ℝ) (θ : ℝ) := ∑ i, rate (p i) θ
/-- The mean of a binomial variable with parameters `s` and `1-p`, given that it is at most `a`. -/
def mean (p : ℝ) (s a : ℕ) :=
  (∑ j ∈ range (a+1), (j : ℝ) * s.choose j * odds p ^ j) / S (odds p) s a
/-- A bound on the support of every maximizer, explicit in `t` and the drift, with a sharper
test using conditional binomial means. -/
def Proposition14 : Prop :=
  ∀ (r n t : ℕ), 2 ≤ r → 1 ≤ t → t ≤ n →
  ∀ p : Fin r → ℝ, Valid p → 0 < drift p →
  (∃! θ, Root p θ) ∧ ∀ θ, Root p θ → B p θ < 1 ∧
  ∀ F : Fin r → Family n, Best p t F →
    let s := (support F).card
    (s : ℝ) < (t+r/(1-θ))/(1-B p θ) ∧
    (t+r/(1-θ))/(1-B p θ) ≤ (1+drift p)/drift p*(t+r*(1+1/(2*drift p))) ∧
    ∃ a : Fin r → ℕ, s-t < ∑ i, a i ∧ ∀ i, 1 ≤ a i ∧ a i ≤ s ∧
      IsLeast {k | s * rate (p i) θ < mean (p i) s k} (a i)

def ratio (p : ℝ) (m j : ℕ) := W p m j / W p m (j-1)
/-- The lengths of the best blocks lie in a window whose width depends only on `r` and `ε`,
or equal `n` below it. At a fixed length the best caps are the greedy choices of the largest
successive ratios, with every resolution of ties. -/
def Window : Prop :=
  ∀ (r n t : ℕ), 2 ≤ r → 1 ≤ t → t ≤ n → ∀ ε : ℝ, 0 < ε →
  ∀ p : Fin r → ℝ, Valid p → ε ≤ drift p → ∀ θ, Root p θ →
  (∀ d ∈ data r n t, (∀ e ∈ data r n t, value p e ≤ value p d) →
    (d.1 : ℝ) ≤ t/(1-B p θ)+(H r ε : ℝ)^6 ∧
    (d.1 = n ∨ t/(1-B p θ)-(H r ε : ℝ)^6 ≤ d.1)) ∧
  ∀ m ∈ Icc t n, ∀ a : Fin r → ℕ, ∑ i, a i = m-t →
    ((∀ b : Fin r → ℕ, ∑ i, b i = m-t → value p (m,b) ≤ value p (m,a)) ↔
      ∀ i j, ∀ u ∈ Icc 1 (a i), ∀ v ∈ Icc (a j+1) m, ratio (p j) m v ≤ ratio (p i) m u)

/-- The maximum product and all maximizing tuples for every positive drift. -/
theorem formula : Formula := by sorry

theorem theorem_one : TheoremOne := by sorry

theorem window : Window := by sorry

theorem proposition14 : Proposition14 := by sorry

end CrossMany
end
