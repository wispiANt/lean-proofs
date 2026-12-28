module

public import Joined.NodeShift

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

noncomputable def modifiedRows {n : ℕ} (I : Row n) (c : Fin n → ℝ) (K : ℕ)
    (h₀ δ ε P : ℝ) (D : Family n) : Family n := by
  classical
  exact univ.filter (fun X => δ*P ≤ nodeResidual I c K 1 h₀ X ∨
    X ∈ D ∧ -ε*P ≤ nodeResidual I c K 1 h₀ X)

theorem modified_rows_shifted {n : ℕ} (I : Row n) (c : Fin n → ℝ) (K : ℕ)
    (h₀ δ ε P : ℝ) (D : Family n) (hc : NodeScore I c) (hD : Shifted D) :
    Shifted (modifiedRows I c K h₀ δ ε P D) := by
  intro X x y h hx hy hxy
  have he := (node_shift I c K 1 h₀ hc X x y hx hy hxy).2.2
  simp only [modifiedRows,mem_filter,mem_univ,true_and] at h ⊢
  rcases h with h | ⟨hd,hr⟩
  · exact Or.inl (h.trans he)
  · exact Or.inr ⟨hD X x y hd hx hy hxy,hr.trans he⟩

end Window.Pairs
