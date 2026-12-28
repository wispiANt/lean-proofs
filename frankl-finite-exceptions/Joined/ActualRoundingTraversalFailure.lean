module

public import Joined.BackwardHistoryRelabelAverage
public import Joined.BackwardRoundingWidth

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

open Classical in
/-- The actual relative traversal failure probability is bounded by
the chance of a bad uniform history budget plus the dyadic error.
The cutoff interval may be smaller than the full private clip. -/
theorem actual_rounding_traversal_failure {a : Parameters} {b : Split a}
    {M : ℕ} {L : ℤ} (f : PrivateRankTests b M L) (hf : f.Valid)
    (hm : b.m ≤ a.n) (W : ℕ) (hK : b.K+W ≤ b.m)
    (hB : ∀ (q : ChainOrders b) u, |f.cutoff q u| ≤ (W : ℤ))
    (u : Fin f.count) (σ : ChainOrders b) (noisy : Bool) (F : Row a.n → ℝ)
    (η : ℝ) (hη : 0 < η)
    (good : ℕ → ((Fin b.m → Option (Fin b.m)) × (Fin b.N → Option (Fin b.N))) → Prop) :
    let re (o : ChainOrders b) : ChainOrders b := (o.1.trans σ.1,o.2.trans σ.2)
    let h (t : ℕ) := backwardChainHistory (b := b) ((W : ℤ)-t)
    let A (t : ℕ) (o : ChainOrders b) :=
      F ((chainOfOrders (if noisy then re o else o)).row ((W : ℤ)-t))
    let T (o : ChainOrders b) := backwardCutoffTime W (max (f.cutoff o u) (f.cutoff (re o) u))
    let U (o : ChainOrders b) := backwardCutoffTime W (min (f.cutoff o u) (f.cutoff (re o) u))
    (∀ i < 2*W, ∀ o, good i (h i o) → |finiteHistoryAverage (fun _ => 1)
      (fun p => A (i+1) p-A i p) (h i) o| ≤ η) →
    (∀ i < 2*W, ∀ o, good i (h i o) → finiteHistoryAverage (fun _ => 1)
      (fun p => (A (i+1) p-A i p)^2) (h i) o ≤ η) →
    (𝔼 o : ChainOrders b, if (η+η^(1/4 : ℝ))*((U o-T o : ℕ) : ℝ) <
      |A (U o) o-A (T o) o| then (1 : ℝ) else 0) ≤
      (𝔼 o : ChainOrders b, if ∀ i < 2*W, good i (h i o) then (0 : ℝ) else 1)+4*Real.sqrt η := by
  classical
  intro re h A T U hDrift hSquare
  have H := actual_backward_stopped_traversal_width f hf hm W hK hB u σ noisy F η hη good hDrift hSquare
  dsimp only at H
  have hU (o : ChainOrders b) : U o ≤ 2*W := by
    have h₁ := abs_le.mp (hB o u)
    have h₂ := abs_le.mp (hB (re o) u)
    apply (backward_cutoff_time_le_iff W _ (le_trans (min_le_left _ _) h₁.2) _).mpr
    push_cast
    omega
  let P (o : ChainOrders b) := (η+η^(1/4 : ℝ))*((U o-T o : ℕ) : ℝ) < |A (U o) o-A (T o) o|
  let Q (o : ChainOrders b) := ∀ i ∈ Ico (T o) (U o), good i (h i o)
  let G (o : ChainOrders b) := ∀ i < 2*W, good i (h i o)
  have hOne (o : ChainOrders b) : (if P o then (1 : ℝ) else 0) ≤
      (if G o then 0 else 1)+(if Q o ∧ P o then 1 else 0) := by
    have hG : G o → Q o := fun hg i hi =>
      hg i ((mem_Ico.mp hi).2.trans_le (hU o))
    by_cases hg : G o
    · by_cases hp : P o <;> simp [hp,hg,hG hg]
    · by_cases hp : P o <;> simp [hp,hg] <;> positivity
  refine (expect_le_expect (fun o _ => hOne o)).trans ?_
  rw [expect_add_distrib]
  exact add_le_add (le_refl _) H

end WindowRanks
