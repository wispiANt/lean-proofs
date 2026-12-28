module

public import Joined.NodeAssemblySmall

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_group_fork {q a b u v : ℕ} (hq : 20 ≤ q)
    (hu : 1 ≤ u) (huv : u ≤ v) (hvu : v ≤ u+1)
    (ha : u*q ≤ a) (ha' : a ≤ u*(q+2)) (hb : v*q ≤ b) (hb' : b ≤ v*(q+2))
    (hab : a ≤ 4*b) (hba : b ≤ 4*a) :
    NodeFork q a b u v (u+v) := by
  have h₁ := Nat.mul_le_mul_right q huv
  have h₂ := Nat.mul_le_mul_right q hvu
  have h₃ := Nat.mul_le_mul_left u hq
  have h₄ := Nat.mul_le_mul_left v hq
  have huq := Nat.mul_le_mul_right q hu
  simp only [Nat.add_mul,Nat.one_mul] at h₂ huq
  rw [Nat.mul_add] at ha' hb'
  unfold NodeFork
  refine ⟨by omega,by omega,hab,hba,by omega,by omega,by omega,by omega,
    Or.inr ⟨by omega,by omega⟩,?_⟩
  intro h
  have hvq := Nat.mul_le_mul_right q (show 10 ≤ u by omega)
  omega

end Window.Pairs
