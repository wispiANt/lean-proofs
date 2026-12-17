module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Powerset

@[expose] public section
noncomputable section
open Filter Topology
namespace TruncatedKatona

abbrev Family (n : ℕ) := Finset (Finset (Fin n))

def coreSize (n t : ℕ) := t + 2 * ((n - t) / 2)

def core (n t : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i => i.val < coreSize n t

def katona (n t k : ℕ) : Family n :=
  Finset.univ.filter fun A =>
    A.card ≤ k ∧ (coreSize n t + t) / 2 ≤ (A ∩ core n t).card

def Admissible {n : ℕ} (t k : ℕ) (F : Family n) : Prop :=
  (∀ A ∈ F, A.card ≤ k) ∧ ∀ A ∈ F, ∀ B ∈ F, t ≤ (A ∩ B).card

def Wins (n t k : ℕ) : Prop :=
  t ≤ k ∧ k ≤ n ∧ Admissible t k (katona n t k) ∧
    ∀ F : Family n, Admissible t k F → F.card ≤ (katona n t k).card

def threshold (n t : ℕ) : ℕ := sInf {k | Wins n t k}

def deviation (n t : ℕ) : ℝ :=
  ((threshold n t : ℝ) - ((n : ℝ) + t) / 2) / Real.sqrt ((n : ℝ) * Real.log n)

theorem sharp_threshold (t : ℕ) (ht : 2 ≤ t) :
    (∀ᶠ n in atTop, IsLeast {k | Wins n t k} (threshold n t)) ∧
    Tendsto (fun n => deviation n t) atTop (𝓝 (1 / 2 : ℝ)) := by
  sorry

end TruncatedKatona
