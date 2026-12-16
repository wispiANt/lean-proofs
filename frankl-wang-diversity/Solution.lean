module

public import OrdinaryDiversity.FranklWang

@[expose] public section

open Finset
namespace FranklWang

theorem franklWang {n k : ℕ} (F : Finset (Finset (Fin n)))
    (hk : 2 ≤ k) (hn : 4*k ≤ n)
    (hu : ∀ A ∈ F, #A = k)
    (hf : ∀ A ∈ F, ∀ B ∈ F, ∃ x ∈ A, x ∈ B) :
    diversity F ≤ (n-3).choose (k-2) := by
  exact (diversity_and_equality F hk hn hu hf).1

theorem franklWang_equality {n k : ℕ} (F : Finset (Finset (Fin n)))
    (hk : 2 ≤ k) (hn : 4*k ≤ n)
    (hu : ∀ A ∈ F, #A = k)
    (hf : ∀ A ∈ F, ∀ B ∈ F, ∃ x ∈ A, x ∈ B) :
    diversity F = (n-3).choose (k-2) ↔
        ∃ T : Finset (Fin n), #T = 3 ∧
          (∀ A ∈ F, 2 ≤ #(A ∩ T)) ∧
          (∀ A : Finset (Fin n), #A = k → #(A ∩ T) = 2 → A ∈ F) := by
  exact (diversity_and_equality F hk hn hu hf).2

end FranklWang
