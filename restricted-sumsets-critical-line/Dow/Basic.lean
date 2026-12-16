module

public import Dow.Imports

@[expose] public section

open Finset
namespace Dow
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def loss (X : Finset G) (s : G) : ℕ := (X.filter fun x => x + s ∉ X).card

def fiber (X Y : Finset G) (i : G) : Finset G := X.filter fun x => x - i ∈ Y

def holes [Fintype G] (X Y : Finset G) (i : G) : Finset G := fiber Xᶜ Yᶜ i

structure Degree (X Y D : Finset G) (r : ℕ) : Prop where
  row : ∀ x ∈ X, (D.filter fun i => x - i ∈ Y).card ≤ r
  col : ∀ y ∈ Y, (D.filter fun i => y + i ∈ X).card ≤ r

@[simp] theorem mem_fiber {X Y : Finset G} {i x : G} :
    x ∈ fiber X Y i ↔ x ∈ X ∧ x - i ∈ Y := mem_filter

@[simp] theorem loss_zero (X : Finset G) : loss X 0 = 0 := by
  simp [loss, filter_eq_empty_iff]

theorem loss_neg (X : Finset G) (s : G) : loss X (-s) = loss X s := by
  have he : #(X.filter fun x => x + -s ∈ X) = #(X.filter fun x => x + s ∈ X) := by
    apply card_bij' (fun x _ => x + -s) (fun x _ => x + s) <;>
      simp_all
  unfold loss
  have h := card_filter_add_card_filter_not (s := X) (fun x => x + s ∈ X)
  have h' := card_filter_add_card_filter_not (s := X) (fun x => x + -s ∈ X)
  omega

theorem loss_add (X : Finset G) (s t : G) :
    loss X (s+t) ≤ loss X s + loss X t := by
  let A := X.filter fun x => x + (s+t) ∉ X
  have h := card_filter_add_card_filter_not (s := A) (fun x => x + s ∈ X)
  change #A ≤ _
  rw [← h, add_comm]
  apply Nat.add_le_add
  · exact card_le_card (filter_subset_filter _ (filter_subset _ _))
  · apply card_le_card_of_injOn (fun x => x + s)
    · intro x hx
      simp only [mem_coe, A, mem_filter] at hx
      exact mem_filter.mpr ⟨hx.2, by rw [add_assoc]; exact hx.1.2⟩
    · exact (add_left_injective s).injOn

theorem holes_card_le [Fintype G] {X Y : Finset G} {h : ℕ}
    (hsize : Fintype.card G ≤ X.card + Y.card + h) (i : G) :
    (holes X Y i).card ≤ (fiber X Y i).card + h := by
  have he : #(fiber X Y i) + #(fiber Xᶜ Y i) = #Y := by
    rw [← card_union_of_disjoint (by
      exact disjoint_left.mpr fun x hx hy => (mem_compl.mp (mem_fiber.mp hy).1) (mem_fiber.mp hx).1)]
    apply card_bij' (fun x _ => x - i) (fun x _ => x + i)
    · simp only [mem_union, mem_fiber]; grind
    · simp only [mem_union, mem_fiber, mem_compl, add_sub_cancel_right]; grind
    · simp
    · simp
  have ht : #(fiber Xᶜ Y i) + #(holes X Y i) = #Xᶜ := by
    simpa [holes, fiber] using card_filter_add_card_filter_not (s := Xᶜ) (fun x => x - i ∈ Y)
  rw [card_compl] at ht
  have := card_le_univ X
  omega

end Dow
