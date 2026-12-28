module

public import Joined.NodeSingleMoment

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

def NodeLeafPools {Ω : Type*} {m N n : ℕ} (σ : Ω → Fin m ↪ Fin n) (τ : Ω → Fin N ↪ Fin n)
    (I : Row n) (F : Finset ℕ → Ω → Row n) (U : Finset ℕ) (z : ℕ → ℕ) (g r : ℕ) (W : ℝ) : Prop :=
  (∀ i ∈ U, 4*z i ≤ g ∧ (z i : ℝ) ≤ W ∧ ∀ x, (F {i} x).card = z i) ∧
  (∀ x, univ.map (σ x) ⊆ I ∧ Disjoint (univ.map (τ x) ∪ F U x) I ∧
    Disjoint (univ.map (σ x) ∪ univ.map (τ x)) (F U x) ∧
    ((I \ univ.map (σ x)).card:ℝ) ≤ r*W ∧ ((Iᶜ \ univ.map (τ x)).card:ℝ) ≤ r*W ∧
    4*(F U x).card ≤ U.card*g) ∧
  ∀ V ⊆ U, ∀ A B, Disjoint A B → A ∪ B = V →
    ∀ x, F V x = F A x ∪ F B x ∧ Disjoint (F A x) (F B x)

theorem node_leaf_split {Ω : Type*} {m N n g r : ℕ} {W : ℝ} {σ : Ω → Fin m ↪ Fin n}
    {τ : Ω → Fin N ↪ Fin n} {I : Row n} {F : Finset ℕ → Ω → Row n}
    {U : Finset ℕ} {z : ℕ → ℕ} (h : NodeLeafPools σ τ I F U z g r W)
    (i j : ℕ) (hi : i ∈ U) (hj : j ∈ U) (hne : i ≠ j) (x : Ω) :
    F {i,j} x = F {i} x ∪ F {j} x ∧ Disjoint (F {i} x) (F {j} x) := by
  exact h.2.2 {i,j} (by rw [insert_subset_iff, singleton_subset_iff]; exact ⟨hi,hj⟩) {i} {j} (by simpa using hne) (by simp) x

end Window.Pairs
