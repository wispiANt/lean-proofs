module

public import Joined.NodeLeafPair

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_leaf_triple {Ω : Type*} {m N n g k r : ℕ} {W : ℝ} {σ : Ω → Fin m ↪ Fin n}
    {τ : Ω → Fin N ↪ Fin n} {I : Row n} {F : Finset ℕ → Ω → Row n}
    {U : Finset ℕ} {z : ℕ → ℕ} (h : NodeLeafPools σ τ I F U z g r W)
    (hu : U.card = 3) (hm : 3*k ≤ m) (hn : 3*g ≤ N) :
    ∃ (i j t : ℕ) (A C R : Row m) (B D T : Row N), i ∈ U ∧ j ∈ U ∧ t ∈ U ∧
      i ≠ j ∧ i ≠ t ∧ j ≠ t ∧ A.card = k ∧ C.card = k ∧ R.card = k ∧
      B.card+z i = g ∧ D.card+z j = g ∧ T.card+z t = g ∧
      Disjoint A C ∧ Disjoint B D ∧ Disjoint (A ∪ C) R ∧ Disjoint (B ∪ D) T ∧
      ∀ x, F U x = F {i} x ∪ F {j} x ∪ F {t} x ∧ Disjoint (F {i} x) (F {j} x) ∧
        Disjoint (F {i} x ∪ F {j} x) (F {t} x) := by
  obtain ⟨i,j,t,hij,hit,hjt,he⟩ := card_eq_three.mp hu
  have hi : i ∈ U := by rw [he]; simp
  have hj : j ∈ U := by rw [he]; simp
  have ht : t ∈ U := by rw [he]; simp
  have hi' := (h.1 i hi).1
  have hj' := (h.1 j hj).1
  have ht' := (h.1 t ht).1
  obtain ⟨A,C,R,ha,hc,hr,hac,har⟩ := node_central_sets m k k k (by omega)
  obtain ⟨B,D,T,hb,hd,ht₀,hbd,hbt⟩ := node_central_sets N (g-z i) (g-z j) (g-z t) (by omega)
  refine ⟨i,j,t,A,C,R,B,D,T,hi,hj,ht,hij,hit,hjt,ha,hc,hr,by omega,by omega,by omega,
    hac,hbd,har,hbt,?_⟩
  intro x
  obtain ⟨h₁,h₂⟩ := h.2.2 U Subset.rfl {i,j} {t} (by simp [Ne.symm hit,Ne.symm hjt])
    (by rw [he]; simp) x
  obtain ⟨h₃,h₄⟩ := node_leaf_split h i j hi hj hij x
  rw [h₃] at h₁ h₂
  exact ⟨h₁,h₄,h₂⟩

end Window.Pairs
