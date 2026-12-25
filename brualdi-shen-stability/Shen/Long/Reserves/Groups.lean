module

public import Shen.Long.Reserves.Allocation
import Mathlib.Data.Finset.Prod

@[expose] public section
namespace BrualdiShen.Long.Reserves
open Finset

variable {m n k : ℕ} (A : Board m n) (x y : Fin m)

def side (r : Fin n) := univ.filter fun i => A i r = A x r

def witnesses (p : Fin m × Fin m) :=
  (pool A x y).filter fun c => A p.1 c = A x c ∧ A p.2 c = A y c

def crossings (r : Fin n) :=
  ((side A x r).erase x) ×ˢ ((side A y r).erase y)

def pairs := (((univ : Finset (Fin m)).erase x).erase y).offDiag

theorem pairs_card (h : x ≠ y) : (pairs x y).card = (m-2)*(m-3) := by
  unfold pairs
  rw [offDiag_card, card_erase_of_mem (mem_erase.mpr ⟨h.symm,mem_univ _⟩),
    card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  rw [Nat.sub_sub, show 1+1 = 2 by rfl, show m-3 = m-2-1 by omega, Nat.mul_sub (m-2) (m-2) 1, mul_one]

theorem witnessed_pairs {r : Fin n} (hr : r ∈ pool A x y) :
    (pairs x y).filter (fun p => r ∈ witnesses A x y p) = crossings A x y r := by
  have h := (mem_filter.mp hr).2
  ext ⟨i,j⟩
  simp only [pairs, mem_filter, mem_offDiag, mem_erase, mem_univ, witnesses, hr,
    crossings, side, mem_product, and_true, true_and]
  constructor
  · rintro ⟨⟨⟨_,hi⟩,⟨hj,_⟩,_⟩,a,b⟩
    exact ⟨⟨hi,a⟩,hj,b⟩
  rintro ⟨⟨hi,a⟩,hj,b⟩
  exact ⟨⟨⟨fun e => h (a.symm.trans (congrArg (fun i => A i r) e)),hi⟩,
    ⟨hj,fun e => h ((congrArg (fun i => A i r) e.symm).trans b)⟩,
    fun e => h (a.symm.trans ((congrArg (fun i => A i r) e).trans b))⟩,a,b⟩

/-- A single disjoint group per nonanchor crossing pair. Signs in a
group are specified relative to the anchors in the actual column. -/
structure Groups (A : Board (2*k) n) where
  x : Fin (2*k)
  y : Fin (2*k)
  distinct : x ≠ y
  ref : Fin n
  mem : ref ∈ pool A x y
  group : Fin (2*k) × Fin (2*k) → Finset (Fin n)
  valid : ∀ p ∈ crossings A x y ref, group p ⊆ witnesses A x y p ∧
    (group p).card = factors k * reserve k
  disjoint : ∀ p ∈ crossings A x y ref, ∀ q ∈ crossings A x y ref,
    p ≠ q → Disjoint (group p) (group q)

theorem groups {A : Board (2*k) n} (h : Balanced A) (hk : 2 ≤ k)
    (hl : (2*k)^6 ≤ 2*n) : Nonempty (Groups A) := by
  have hn : 0 < n := by
    have ht : 0 < (2*k)^6 := Nat.pow_pos (by omega)
    omega
  let a : Fin (2*k) := ⟨0,by omega⟩
  obtain ⟨b,hab,hp⟩ := anchors A h hn a
  have hc : (pairs a b).card * (factors k * reserve k) ≤ (pool A a b).card := by
    rw [pairs_card a b hab]
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
    simp only [← Nat.mul_assoc]
    exact (capacity hk hl).trans hp
  obtain ⟨r,hr,rank⟩ := reference (pool A a b) (pairs a b) (witnesses A a b)
    _ (card_pos.mp (by omega)) (fun _ _ => filter_subset _ _) hc
  rw [witnessed_pairs A a b hr] at rank
  obtain ⟨G,hG,hd⟩ := allocate _ _ _ rank
  exact ⟨⟨a,b,hab,r,hr,G,hG,hd⟩⟩

end BrualdiShen.Long.Reserves
