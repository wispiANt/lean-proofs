module

public import Mathlib.Algebra.GCDMonoid.FinsetLemmas
public import Mathlib.Algebra.Group.Pointwise.Finset.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fin.Tuple.NatAntidiagonal
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.GCD
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Sym.Card
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Abel
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Asymptotics.Lemmas

@[expose] public section

/-! Statements of the results, using Awan et al.'s definitions.
The challenges are propositions so this file can be checked independently. -/
open Finset Filter Topology Asymptotics
open scoped Pointwise

namespace Sumsets

/-! Definitions copied verbatim from Awan's formalization (`RequestProject/Defs.lean`). -/

/-- `\binom{[q]}{k}`: the `k`-element subsets of `[q] = {1, …, q}`, as finsets of integers. -/
def kSubsets (q k : ℕ) : Finset (Finset ℤ) := (Finset.Icc (1 : ℤ) q).powersetCard k

/-- `M_{h,k} = \binom{h+k-1}{k-1}`, the maximal possible size of `hA` for `|A| = k`. -/
def M (h k : ℕ) : ℕ := (h + k - 1).choose (k - 1)

/-- `M_{ℓ-1,k}`, with the convention `M_{-1,k} = 0`. -/
def Mpred (ℓ k : ℕ) : ℕ := if ℓ = 0 then 0 else M (ℓ - 1) k

/-- `P_ℓ = M_{h,k} - M_{ℓ-1,k}`. -/
def P (h k ℓ : ℕ) : ℕ := M h k - Mpred ℓ k

/-- The number of `A ∈ \binom{[q]}{k}` with `|hA| = v`. -/
def sizeCount (h k q v : ℕ) : ℕ := ((kSubsets q k).filter (fun A => (h • A).card = v)).card


/-- The list has h distinct members and each is strictly more frequent
than every value outside the list. Ties inside the list are allowed. -/
def ImprovedFrequency : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∃ c : ℕ, 0 < c ∧ ∀ h q : ℕ, 2 ≤ h → c*h^(2*k-4) < q →
    ((range h).image (P h k)).card = h ∧
    ∀ ℓ < h, ∀ y ∉ (range h).image (P h k),
      sizeCount h k q y < sizeCount h k q (P h k ℓ)

/-- Uniform sampling from all k-subsets. The denominator is positive eventually. -/
def SharpThreshold : Prop :=
  ∀ (k : ℕ) (h q : ℕ → ℕ), 4 ≤ k → Tendsto q atTop atTop →
    (Tendsto (fun n => (sizeCount (h n) k (q n) (M (h n) k) : ℝ) / (q n).choose k)
      atTop (𝓝 1) ↔
    (fun n => (h n:ℝ)) =o[atTop] (fun n => (q n:ℝ) ^ (1 / ((k-2:ℕ):ℝ))))

/-- Question 2, eventual monotonicity for h = 2 and k = 4. -/
def Counterexample : Prop :=
  let U := fun q => ((kSubsets q 4).filter fun X => (X + X).card < 10).card
  let F := fun q : ℕ => q * (U q:ℝ) / q.choose 4
  (∀ n : ℕ, 3 ≤ n → F (12*n) < F (12*n+1) ∧ F (12*n+2) < F (12*n+1)) ∧
    (¬ ∃ N, MonotoneOn F (Set.Ici N)) ∧ (¬ ∃ N, AntitoneOn F (Set.Ici N))

theorem improved_frequency : ImprovedFrequency := sorry

theorem sharp_threshold : SharpThreshold := sorry

theorem counterexample : Counterexample := sorry

end Sumsets
