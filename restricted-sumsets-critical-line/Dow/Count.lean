module

public import Dow.Basic

@[expose] public section

open Finset
namespace Dow
variable {G : Type*} [AddCommGroup G] [DecidableEq G] {X Y D S : Finset G} {r : ℕ}

theorem Degree.mono (hd : Degree X Y D r) (hs : S ⊆ D) : Degree X Y S r :=
  ⟨fun x hx => (card_le_card (filter_subset_filter _ hs)).trans (hd.row x hx),
   fun y hy => (card_le_card (filter_subset_filter _ hs)).trans (hd.col y hy)⟩

theorem Degree.sum_le (hd : Degree X Y D r) : ∑ i ∈ D, #(fiber X Y i) ≤ #X * r := by
  simp only [fiber, card_filter]
  rw [sum_comm]
  apply le_trans (sum_le_sum (s := X) (g := fun _ => r) ?_) (by simp)
  intro x hx
  simpa only [card_filter] using hd.row x hx

theorem loss_sub [Fintype G] {h : ℕ} (hg : Fintype.card G ≤ #X + #Y + h) (i j : G) :
    loss X (i-j) ≤ #(fiber X Y i) + #(fiber X Y j) + h := by
  let T := X.filter fun x => x + (i-j) ∉ X
  have ht := card_filter_add_card_filter_not (s := T) (fun x => x-j ∈ Y)
  suffices #T ≤ #(fiber X Y j) + #(holes X Y i) by
    have := holes_card_le hg i
    unfold loss
    change #T ≤ _
    omega
  rw [← ht]
  apply Nat.add_le_add (card_le_card (filter_subset_filter _ (filter_subset _ _)))
  apply card_le_card_of_injOn (fun x => x + (i-j)) _ (add_left_injective _).injOn
  intro x hx
  simp only [mem_coe, mem_filter, T] at hx
  simpa only [mem_coe, holes, mem_fiber, mem_compl, show x + (i-j) - i = x-j by abel]
    using And.intro hx.1.2 hx.2

end Dow
