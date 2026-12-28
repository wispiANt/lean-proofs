module

public import Joined.NodeCentralSets
public import Joined.NodeLeafPools

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_leaf_pair {Ω : Type*} {m N n g k r : ℕ} {W : ℝ} {σ : Ω → Fin m ↪ Fin n}
    {τ : Ω → Fin N ↪ Fin n} {I : Row n} {F : Finset ℕ → Ω → Row n}
    {U : Finset ℕ} {z : ℕ → ℕ} (h : NodeLeafPools σ τ I F U z g r W)
    (hu : U.card = 2) (hm : 2*k ≤ m) (hn : 2*g ≤ N) :
    ∃ (i j : ℕ) (A C : Row m) (B D : Row N), i ∈ U ∧ j ∈ U ∧ i ≠ j ∧
      A.card = k ∧ C.card = k ∧ B.card+z i = g ∧ D.card+z j = g ∧
      Disjoint A C ∧ Disjoint B D ∧ ∀ x, F U x = F {i} x ∪ F {j} x ∧
        Disjoint (F {i} x) (F {j} x) := by
  obtain ⟨i,j,hij,he⟩ := card_eq_two.mp hu
  have hi : i ∈ U := by rw [he]; simp
  have hj : j ∈ U := by rw [he]; simp
  have hi' := (h.1 i hi).1
  have hj' := (h.1 j hj).1
  obtain ⟨A,C,_,ha,hc,_,hac,_⟩ := node_central_sets m k k 0 (by omega)
  obtain ⟨B,D,_,hb,hd,_,hbd,_⟩ := node_central_sets N (g-z i) (g-z j) 0 (by omega)
  refine ⟨i,j,A,C,B,D,hi,hj,hij,ha,hc,by omega,by omega,hac,hbd,?_⟩
  intro x
  rw [he]
  exact node_leaf_split h i j hi hj hij x

end Window.Pairs
