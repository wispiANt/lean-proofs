module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Combinatorics.SetFamily.KruskalKatona

@[expose] public section

open Finset
namespace FranklWang

/-- Ordinary diversity, the size minus the maximum degree. -/
def diversity {α : Type*} [Fintype α] [DecidableEq α] (F : Finset (Finset α)) : ℕ :=
  #F - univ.sup (fun i => #(F.filter (fun A => i ∈ A)))

theorem franklWang {n k : ℕ} (F : Finset (Finset (Fin n)))
    (hk : 2 ≤ k) (hn : 4*k ≤ n)
    (hu : ∀ A ∈ F, #A = k)
    (hf : ∀ A ∈ F, ∀ B ∈ F, ∃ x ∈ A, x ∈ B) :
    diversity F ≤ (n-3).choose (k-2) := by
  sorry

theorem franklWang_equality {n k : ℕ} (F : Finset (Finset (Fin n)))
    (hk : 2 ≤ k) (hn : 4*k ≤ n)
    (hu : ∀ A ∈ F, #A = k)
    (hf : ∀ A ∈ F, ∀ B ∈ F, ∃ x ∈ A, x ∈ B) :
    diversity F = (n-3).choose (k-2) ↔
        ∃ T : Finset (Fin n), #T = 3 ∧
          (∀ A ∈ F, 2 ≤ #(A ∩ T)) ∧
          (∀ A : Finset (Fin n), #A = k → #(A ∩ T) = 2 → A ∈ F) := by
  sorry

end FranklWang
