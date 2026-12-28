module

public import Mathlib.Tactic
public import Joined.GroupBisection

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

def NodeFork (q a b u v g : ℕ) : Prop :=
  2 ≤ a ∧ 2 ≤ b ∧ a ≤ 4*b ∧ b ≤ 4*a ∧ g ≤ a+b ∧
  (g ≤ 1 → a+b ≤ q+2) ∧ 2*u ≤ g+1 ∧ 2*v ≤ g+1 ∧
  ((a < q ∧ b < q ∧ a+b ≤ q+2) ∨ (q ≤ a ∧ q ≤ b)) ∧
  (20 ≤ g → q ≤ a ∧ q ≤ b ∧ 5*a ≤ 3*(a+b) ∧ 5*b ≤ 3*(a+b))

inductive NodeAssembly (q : ℕ) : ℕ → ℕ → ℕ → Prop
  | pair : NodeAssembly q 2 1 0
  | triple : NodeAssembly q 3 1 1
  | join {a b u v g t w : ℕ} : NodeAssembly q a u t → NodeAssembly q b v w →
      NodeFork q a b u v g → NodeAssembly q (a+b) g (t+w)

theorem node_assembly_small {q : ℕ} (hq : 20 ≤ q) (bs : List ℕ) (h : GroupBisection bs)
    (hb : ∀ b ∈ bs, b = 2 ∨ b = 3) (hs : bs.sum ≤ q+2) :
    2 ≤ bs.sum ∧ NodeAssembly q bs.sum 1 (bs.count 3) := by
  induction h with
  | leaf b =>
    rcases hb b (by simp) with rfl|rfl
    · simpa using (NodeAssembly.pair (q := q))
    · simpa using And.intro (show 2 ≤ 3 by decide) (NodeAssembly.triple (q := q))
  | join X Y _ _ _ _ hx hy ihx ihy =>
    rw [List.sum_append] at hs ⊢
    rw [List.count_append]
    obtain ⟨ha,pa⟩ := ihx (fun b h => hb b (List.mem_append_left _ h)) (by omega)
    obtain ⟨hb',pb⟩ := ihy (fun b h => hb b (List.mem_append_right _ h)) (by omega)
    exact ⟨by omega,NodeAssembly.join pa pb (by unfold NodeFork;omega)⟩

end Window.Pairs
