module
public import OneEighth.Truncation

@[expose] public section


/-! A subcube of codimension `k` has diameter `n-k`, so thresholds above `n-k` are free. -/
namespace FangHuang
open Finset
variable {n : ℕ}

theorem trunc_mono_cost {s t : ℕ} (h : s ≤ t) (F : Finset (Vertex n)) :
    cost (truncCost s) F ≤ cost (truncCost t) F := by
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  unfold truncCost
  exact_mod_cast (show min (hammingDist x y) s ≤ min (hammingDist x y) t by omega)

theorem cube_dist (C : Finset (Vertex n)) (Q : Finset (Fin n)) (b : Q → Bool)
    (hc : ∀ x : Vertex n, x ∈ C ↔ ∀ i : Q, x i.val = b i) {x y : Vertex n} (hx : x ∈ C)
    (hy : y ∈ C) : hammingDist x y ≤ n - Q.card := by
  have hs : univ.filter (fun i => x i ≠ y i) ⊆ Qᶜ := by
    intro i hi
    apply mem_compl.mpr
    intro him
    exact (mem_filter.mp hi).2 (((hc x).mp hx ⟨i,him⟩).trans ((hc y).mp hy ⟨i,him⟩).symm)
  apply (card_le_card hs).trans
  rw [card_compl, Fintype.card_fin]

/-- Thresholds beyond the diameter of the subcube follow from the diameter itself. -/
theorem trunc_past_diameter (t : ℕ) (F C : Finset (Vertex n)) (Q : Finset (Fin n)) (b : Q → Bool)
    (hc : ∀ x : Vertex n, x ∈ C ↔ ∀ i : Q, x i.val = b i) (ht : n - Q.card ≤ t)
    (h : cost (truncCost (n - Q.card)) C ≤ cost (truncCost (n - Q.card)) F) :
    cost (truncCost t) C ≤ cost (truncCost t) F := by
  refine le_trans (le_of_eq ?_) (h.trans (trunc_mono_cost ht F))
  refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
  have := cube_dist C Q b hc hx hy
  unfold truncCost
  rw [min_eq_left this, min_eq_left (this.trans ht)]

end FangHuang
