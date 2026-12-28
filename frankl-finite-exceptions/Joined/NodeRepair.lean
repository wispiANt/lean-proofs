module

public import Joined.ArtificialPartitionShift
public import Joined.NodeShift

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

def repairRows {n : ℕ} (I : Row n) (c : Fin n → ℝ) (K g L : ℕ)
    (h₀ ε P : ℝ) (X : Row n) : Prop :=
  X.card = K+g ∧ (X ∩ I).card ≤ K+L ∧ -ε*P ≤ nodeResidual I c K 1 h₀ X

def nodeRepair {n : ℕ} (I : Row n) (c : Fin n → ℝ) (K g L : ℕ)
    (h₀ ε P : ℝ) (D : Family n) (b budget : ℕ) (X : Row n) : Prop :=
  ∃ R T : Fin b → Row n, (∀ z, z ∈ X ↔ ∃ i, z ∈ R i) ∧
    (∀ i j, i ≠ j → Disjoint (R i) (R j)) ∧
    (∀ i, repairRows I c K g L h₀ ε P (R i) ∧ T i ∈ D ∧ (R i).card = (T i).card) ∧
    (∑ i, (R i \ T i).card) ≤ budget

theorem node_repair_shift {n : ℕ} (I : Row n) (c : Fin n → ℝ) (K g L : ℕ)
    (h₀ ε P : ℝ) (D : Family n) (b budget : ℕ) (X : Row n) (x y : Fin n)
    (hc : NodeScore I c) (hD : Shifted D) (hx : x ∈ X) (hy : y ∉ X) (hxy : x < y)
    (h : nodeRepair I c K g L h₀ ε P D b budget X) :
    nodeRepair I c K g L h₀ ε P D b budget (rightShift X x y) := by
  obtain ⟨R,T,hp,hd,ht,hb⟩ := h
  obtain ⟨R',T',hp',hd',ht',hb'⟩ := artificial_partition_shift b X R T
    (repairRows I c K g L h₀ ε P) (fun Z => Z ∈ D) x y hx hy hp hd
    (fun i => (ht i).1) (fun i => (ht i).2.1) (fun i => (ht i).2.2)
    (fun Z hz hx' hy' => by
      obtain ⟨he,hi,hr⟩ := node_shift I c K 1 h₀ hc Z x y hx' hy' hxy
      exact ⟨he.trans hz.1,hi.trans hz.2.1,hz.2.2.trans hr⟩)
    (fun Z hz hx' hy' => hD Z x y hz hx' hy' hxy)
  exact ⟨R',T',hp',hd',ht',hb'.trans hb⟩

end Window.Pairs
