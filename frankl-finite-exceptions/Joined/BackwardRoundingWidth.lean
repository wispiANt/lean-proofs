module

public import Joined.BackwardCutoffTime
public import Joined.UniformStoppedFieldTraversal

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

/-- After the larger cutoff has been reached, its exact time is
determined by the original backward history, with the perturbation
and private choice fixed. -/
theorem backward_max_cutoff_time_measurable_width {a : Parameters} {b : Split a}
    {M : ℕ} {L : ℤ} (f : PrivateRankTests b M L) (hf : f.Valid)
    (hm : b.m ≤ a.n) (W : ℕ) (hK : b.K+W ≤ b.m)
    (hB : ∀ (q : ChainOrders b) u, f.cutoff q u ≤ (W : ℤ))
    (u : Fin f.count) (o p σ : ChainOrders b) (t : ℕ)
    (hHist : backwardChainHistory ((W : ℤ)-t) o = backwardChainHistory ((W : ℤ)-t) p) :
    let T (q : ChainOrders b) := backwardCutoffTime W
      (max (f.cutoff q u) (f.cutoff (q.1.trans σ.1,q.2.trans σ.2) u))
    (T o ≤ t ↔ T p ≤ t) ∧ (T o ≤ t → T o = T p) := by
  intro T
  have hComp (j : ℕ) (hj : j ≤ t) : T o ≤ j ↔ T p ≤ j := by
    let i : ℤ := (W : ℤ)-j
    have hI : ((b.K : ℤ)+i).toNat ≤ b.m := by omega
    have hNested : backwardChainHistory i o = backwardChainHistory i p :=
      backward_chain_history_nested (by dsimp [i]; omega : (W : ℤ)-t ≤ i) hHist
    unfold T
    rw [backward_cutoff_time_le_iff _ _ (max_le_iff.mpr ⟨hB o u,hB (o.1.trans σ.1,o.2.trans σ.2) u⟩),
      backward_cutoff_time_le_iff _ _ (max_le_iff.mpr ⟨hB p u,hB (p.1.trans σ.1,p.2.trans σ.2) u⟩)]
    exact backward_max_cutoff_measurable f hf hm i hI u o p σ hNested
  refine ⟨hComp t le_rfl,?_⟩
  intro hTo
  have hTp := (hComp t le_rfl).mp hTo
  exact le_antisymm ((hComp (T p) hTp).mpr le_rfl) ((hComp (T o) hTo).mp le_rfl)

open Classical in
/-- Between the actual original and relabelled cutoffs, any adapted
field obeys the relative stopped comparison on the event that its
conditional drift and second-moment budgets are small. This version
uses a fixed relabelling and one fixed private choice. -/
theorem actual_backward_stopped_traversal_width {a : Parameters} {b : Split a}
    {M : ℕ} {L : ℤ} (f : PrivateRankTests b M L) (hf : f.Valid)
    (hm : b.m ≤ a.n) (W : ℕ) (hK : b.K+W ≤ b.m)
    (hB : ∀ (q : ChainOrders b) u, |f.cutoff q u| ≤ (W : ℤ)) (u : Fin f.count)
    (σ : ChainOrders b) (noisy : Bool) (F : Row a.n → ℝ)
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
    (𝔼 o : ChainOrders b, if (∀ i ∈ Ico (T o) (U o), good i (h i o)) ∧
      (η+η^(1/4 : ℝ))*((U o-T o : ℕ) : ℝ) < |A (U o) o-A (T o) o|
      then (1 : ℝ) else 0) ≤ 4*Real.sqrt η := by
  intro re h A T U hDrift hSquare
  have hT (o : ChainOrders b) : T o ≤ U o ∧ U o ≤ 2*W := by
    have h₁ := abs_le.mp (hB o u)
    have h₂ := abs_le.mp (hB (re o) u)
    have h₃ : -(W : ℤ) ≤ f.cutoff o u := by exact_mod_cast h₁.1
    have h₄ : -(W : ℤ) ≤ f.cutoff (re o) u := by exact_mod_cast h₂.1
    have h₅ : f.cutoff o u ≤ (W : ℤ) := by exact_mod_cast h₁.2
    have h₆ : f.cutoff (re o) u ≤ (W : ℤ) := by exact_mod_cast h₂.2
    constructor
    · unfold T U backwardCutoffTime
      omega
    · exact (backward_cutoff_time_le_iff W _ (min_le_of_left_le h₅) _).mpr (by omega)
  have hNested (i : ℕ) (_ : i ≤ 2*W) (j : ℕ) (hj : j ≤ i) (o p : ChainOrders b)
      (he : h i o = h i p) : h j o = h j p :=
    backward_chain_history_nested (by omega : (W : ℤ)-i ≤ (W : ℤ)-j) he
  have hAdapt (i : ℕ) (_ : i ≤ 2*W) (o p : ChainOrders b) (he : h i o = h i p) :
      A i o = A i p := by
    have hI : ((b.K : ℤ)+((W : ℤ)-i)).toNat ≤ b.m := by omega
    have h₁ := backward_chain_history_row hm ((W : ℤ)-i) hI he
    have h₂ := backward_chain_history_row hm ((W : ℤ)-i) hI
      (backward_chain_history_relabel ((W : ℤ)-i) o p σ he)
    unfold A
    cases noisy <;> simp only [Bool.false_eq_true,if_false,if_true,re,h₁,h₂]
  have hStop (i : ℕ) (_ : i < 2*W) (o p : ChainOrders b) (he : h i o = h i p) :
      T o ≤ i → T o = T p :=
    (backward_max_cutoff_time_measurable_width f hf hm W hK (fun q v => (abs_le.mp (hB q v)).2) u o p σ i he).2
  exact uniform_stopped_field_traversal (2*W) T U hT η hη h good A hNested hAdapt hStop hDrift hSquare

end WindowRanks
