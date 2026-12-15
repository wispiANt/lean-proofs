module

public import RequestProject.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Asymptotics.Lemmas

@[expose] public section

/-! The three statements of `Challenge.lean`, with the same definitions and the same imports,
for use by `Solution.lean` (which may not import `Challenge`). -/
open Finset Filter Topology Asymptotics
open scoped Pointwise

namespace Sumsets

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

end Sumsets
