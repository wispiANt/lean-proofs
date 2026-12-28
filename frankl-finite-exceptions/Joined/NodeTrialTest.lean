module

public import Joined.NodeRowCounts
public import Joined.NodeShiftMany
public import Joined.TrialPrivateCutoff

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

noncomputable def nodeTrial {m N n : ℕ} (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n)
    (F : Row n) (M : ℕ) (D : Family n) (i : ℤ) (X : Row m) (Y : Row N) : Bool :=
  @decide (i = -(M:ℤ) ∨ (X.map σ ∪ Y.map τ) ∪ F ∈ D) (Classical.propDecidable _)

theorem node_trial_test {m N n : ℕ} (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n)
    (I F : Row n) (hin : univ.map σ ⊆ I) (hout : Disjoint (univ.map τ ∪ F) I)
    (hf : Disjoint (univ.map τ) F) (c : Fin n → ℝ) (K L M : ℕ)
    (h₀ δ ε P : ℝ) (D : Family n) (hc : NodeScore I c) (hD : Shifted D)
    (A : Row m) (B : Row N) :
    TrialRankTest (-(M:ℤ)) L A B
      (nodeTrial σ τ F M (modifiedRows I c K h₀ δ ε P D)) := by
  constructor
  · intro X U _ _
    simp [nodeTrial]
  intro i hi j hj hij X Y U V hX hV hx hy hu hv h
  simp only [nodeTrial,decide_eq_true_eq] at h ⊢
  rcases h with h|h
  · exact Or.inl (by have := (mem_Icc.mp hi).1;omega)
  right
  refine node_shift_many _ (modified_rows_shifted I c K h₀ δ ε P D hc hD) _ _ ?_ ?_ h
  · rw [(node_row_counts σ τ I F hin hout hf Y V).1,(node_row_counts σ τ I F hin hout hf X U).1]
    omega
  intro x h₁ y h₂
  have ha := map_subset_map (f := σ) |>.mpr hX
  have hb := map_subset_map (f := τ) |>.mpr hV
  have hx' : x ∈ Y.map σ := by grind
  have hy' : y ∈ U.map τ := by grind
  exact hc.1 x (hin (map_subset_map.mpr (subset_univ Y) hx')) y
    (fun hy => disjoint_left.mp hout (mem_union_left _ (map_subset_map.mpr (subset_univ U) hy')) hy)

end Window.Pairs
