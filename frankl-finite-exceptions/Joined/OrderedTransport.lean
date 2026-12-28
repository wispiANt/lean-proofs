module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Data.Fintype.Order
public import Mathlib.Order.Interval.Finset.Fin
public import Joined.Ordered

@[expose] public section

universe u v w

open Finset

namespace WindowSlices

noncomputable instance (m k : ℕ) : Fintype (Slice m k) :=
  Fintype.ofEquiv (orderedSlice m k) (sortSample m k).symm

/-- Coordinatewise order after sorting. -/
def SortedLE {m k : ℕ} (X Y : Slice m k) : Prop :=
  sortSample m k X ≤ sortSample m k Y

def lowerCount {m : ℕ} (X : Finset (Fin m)) (b : Fin m) :=
  (X.filter (· ≤ b)).card

private theorem lowerCount_sorted {m k : ℕ} (X : Slice m k) (b : Fin m) :
    lowerCount X.val b = (univ.filter (fun i => (sortSample m k X).val i ≤ b)).card := by
  let f := (sortSample m k X).val
  have hf : StrictMono f := (sortSample m k X).property
  have he : X.val.filter (· ≤ b) =
      (univ.filter (fun i => f i ≤ b)).image f := by
    ext v
    simp only [mem_filter, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨hv, h⟩
      obtain ⟨i, rfl⟩ : v ∈ Set.range (X.val.orderEmbOfFin X.property) := by
        rw [Finset.range_orderEmbOfFin]
        exact hv
      exact ⟨i, h, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨Finset.orderEmbOfFin_mem _ _ _, hi⟩
  rw [lowerCount, he, Finset.card_image_of_injective _ hf.injective]

theorem sortedLE_iff_lowerCount {m k : ℕ} (X Y : Slice m k) :
    SortedLE X Y ↔ ∀ b, lowerCount Y.val b ≤ lowerCount X.val b := by
  constructor
  · intro h b
    rw [lowerCount_sorted, lowerCount_sorted]
    exact card_le_card fun i hi => mem_filter.mpr ⟨mem_univ _,
      (h i).trans (mem_filter.mp hi).2⟩
  · intro h i
    by_contra! hi
    let x := (sortSample m k X).val
    let y := (sortSample m k Y).val
    have hx : StrictMono x := (sortSample m k X).property
    have hy : StrictMono y := (sortSample m k Y).property
    change y i < x i at hi
    have hL : Iic i ⊆ univ.filter (fun j => y j ≤ y i) := fun j hj =>
      mem_filter.mpr ⟨mem_univ _, hy.monotone (mem_Iic.mp hj)⟩
    have hR : univ.filter (fun j => x j ≤ y i) ⊆ Iio i := by
      intro j hj
      rw [mem_Iio]
      by_contra! hij
      exact (not_le_of_gt hi) ((hx.monotone hij).trans (mem_filter.mp hj).2)
    have h' := h (y i)
    rw [lowerCount_sorted, lowerCount_sorted] at h'
    exact (not_lt_of_ge ((card_le_card hL).trans (h'.trans (card_le_card hR))))
      (by simp)

def complement {m k : ℕ} (X : Slice m k) : Slice m (m - k) :=
  ⟨X.valᶜ, by rw [card_compl, Fintype.card_fin, X.property]⟩

private theorem lowerCount_complement {m : ℕ} (X : Finset (Fin m)) (b : Fin m) :
    lowerCount Xᶜ b + lowerCount X b = (Iic b).card := by
  unfold lowerCount
  have h₁ : Xᶜ.filter (· ≤ b) = (Iic b).filter (· ∉ X) := by ext i; simp [and_comm]
  have h₂ : X.filter (· ≤ b) = (Iic b).filter (· ∈ X) := by ext i; simp [and_comm]
  rw [h₁, h₂, add_comm, card_filter_add_card_filter_not]

/-- Complement reverses the sorted order, as needed for paper 2.7(b). -/
theorem sortedLE_complement {m k : ℕ} {X Y : Slice m k} (h : SortedLE X Y) :
    SortedLE (complement Y) (complement X) := by
  rw [sortedLE_iff_lowerCount] at h ⊢
  intro b
  have hx := lowerCount_complement X.val b
  have hy := lowerCount_complement Y.val b
  have hh := h b
  change lowerCount X.valᶜ b ≤ lowerCount Y.valᶜ b
  omega

end WindowSlices
