module

public import Limit335

@[expose] public section

/-! Reference pattern and exact uniqueness at the limiting score. -/
noncomputable section
open Classical SimpleGraph Filter Topology
namespace Trees335.Odd
variable {s : ℕ}

theorem reference_data {m : ℕ} (ok : feasible s m) :
    Fintype.card (Node s m) = m+1 ∧ (graph s m).IsTree ∧
    (graph s m).IsVertexCover (hubs s m) ∧
    ∀ j k, ¬ (graph s m).Adj (labels s m (some j)) (labels s m (some k)) := by
  refine ⟨?_,tree _ _,hubSet_cover _ _ _,?_⟩
  · rw [← Nat.card_eq_fintype_card]
    exact graph_size ok
  · intro j k
    simp [model_direct]

theorem reference_value {m : ℕ} (ok : feasible s m) :
    (reference s m).value = envelope (ell s m) (best (ell s m)) (best (ell s m)) :=
  model_score ok

theorem from_cost {V : Type} [Fintype V] {C : Set V} {G : SimpleGraph V} {m : ℕ}
    (x : Option (Fin s) ≃ C) {P Q : Pattern s}
    (ok : feasible s m) (size : Fintype.card V = m+1)
    (ht : G.IsTree) (cover : G.IsVertexCover C)
    (noHigh : ∀ i j, ¬ G.Adj (x (some i)) (x (some j)))
    (tag : pattern x G m = P) (ref : reference s m = Q) (win : P.cost ≤ Q.cost) :
    Nonempty (G ≃g graph s m) := by
  refine from_score x ok size ht cover noHigh ?_
  rw [← tag, ← ref, Pattern.cost, Pattern.cost, pattern_value, reference_value ok] at win
  have same : (pattern x G m).t = (reference s m).t := rfl
  rw [same] at win
  have bound : (objective x G m : ℝ) ≤
      (envelope (ell s m) (best (ell s m)) (best (ell s m)) : ℝ) := by linarith
  exact_mod_cast bound

theorem reference_loss {m : ℕ → ℕ} (Q : Pattern s) (hm : Tendsto m atTop atTop)
    (hs : 1 ≤ s) (eq : ∀ᶠ i in atTop, reference s (m i) = Q) :
    Tendsto (fun i => 16*(scale s (m i))^2 * sqLoss (positives (graph s (m i))) s
      (2*scale s (m i)) (scale s (m i))) atTop (𝓝 Q.cost) := by
  refine fixed_loss (V := fun i => Node s (m i)) (fun i => graph s (m i))
    (fun i => hubs s (m i)) (fun i => labels s (m i)) Q hm ?_
  filter_upwards [eq,hm.eventually (eventually_ge_atTop ((s+1)*(4*s+1)))] with i tag big
  obtain ⟨size,tree,cov,high⟩ := reference_data (feasible_of_large s (m i) hs big)
  exact ⟨size,tree,cov,high,tag⟩

end Trees335.Odd
