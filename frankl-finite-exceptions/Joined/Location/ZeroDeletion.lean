module

public import Mathlib.Order.Fin.Basic
public import Joined.Location.DeletionRankOrder
public import Joined.Location.EndPlacement

@[expose] public section

namespace Window.Location

open Finset

/-- Deleting a zero at a fixed index. This is inverse to the corresponding
zero insertion on words that omit that index. -/
def deleteAt {M : ℕ} (z : Fin (M+1)) (X : Row (M+1)) : Row M :=
  Finset.univ.filter fun i => z.succAbove i ∈ X

theorem deleteAt_map {M : ℕ} (z : Fin (M+1)) (X : Row (M+1)) (hz : z ∉ X) :
    (deleteAt z X).map z.succAboveEmb = X := by
  ext x
  constructor
  · intro hx
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
    exact (mem_filter.mp hi).2
  · intro hx
    have hn : x ≠ z := fun e => hz (e ▸ hx)
    obtain ⟨i, rfl⟩ := (show x ∈ Set.range z.succAbove from by rw [Fin.range_succAbove]; exact hn)
    exact mem_map.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hx⟩,rfl⟩

theorem deleteAt_order_card {M d : ℕ} (z : Fin (M+1)) (X : Row (M+1))
    (hz : z ∉ X) (hX : X.card = d) : (deleteAt z X).card = d := by
  rw [← card_map z.succAboveEmb,deleteAt_map z X hz,hX]

theorem deleteAt_position {M d : ℕ} (z : Fin (M+1)) (X : Row (M+1))
    (hz : z ∉ X) (hX : X.card = d) (i : Fin d) :
    let x := X.orderEmbOfFin hX i
    ((deleteAt z X).orderEmbOfFin (deleteAt_order_card z X hz hX) i).val =
      x.val - (if z < x then 1 else 0) := by
  intro x
  let R := (deleteAt z X).orderEmbOfFin (deleteAt_order_card z X hz hX)
  let f : Fin d → Fin (M+1) := fun j => z.succAbove (R j)
  have hf : StrictMono f := (Fin.succAboveOrderEmb z).strictMono.comp R.strictMono
  have hF : f = X.orderEmbOfFin hX := by
    apply orderEmbOfFin_unique hX _ hf
    intro j
    have h := orderEmbOfFin_mem (deleteAt z X) (deleteAt_order_card z X hz hX) j
    exact (mem_filter.mp h).2
  have hi : z.succAbove (R i) = x := congrFun hF i
  change (R i).val = x.val - (if z < x then 1 else 0)
  rw [← hi]
  by_cases h : z ≤ (R i).castSucc
  · have hh : z < (R i).succ := by
      change z.val < (R i).val+1
      change z.val ≤ (R i).val at h
      omega
    rw [Fin.succAbove_of_le_castSucc _ _ h, ite_eq_left hh]
    simp
  · have hh : ¬ z < (R i).castSucc := by
      change ¬ z.val < (R i).val
      change ¬ z.val ≤ (R i).val at h
      omega
    rw [Fin.succAbove_of_castSucc_lt _ _ (lt_of_not_ge h),ite_eq_right hh]
    simp

/-- Deletion at any chosen zero ordinal is monotone in the original ordered
word. When two one coordinates coincide, the number of zeros to their left
is the same in the two words. -/
theorem delete_zero_ordinal_order {M d : ℕ} (X Y : Row (M+1))
    (hX : X.card = d) (hY : Y.card = d)
    (hXY : ∀ i, X.orderEmbOfFin hX i ≤ Y.orderEmbOfFin hY i)
    (j : Fin (M+1-d)) :
    let x := Xᶜ.orderEmbOfFin (by rw [card_compl,Fintype.card_fin,hX]) j
    let y := Yᶜ.orderEmbOfFin (by rw [card_compl,Fintype.card_fin,hY]) j
    ∀ i, ((deleteAt x X).orderEmbOfFin
      (deleteAt_order_card x X (mem_compl.mp (orderEmbOfFin_mem _ _ _)) hX) i) ≤
      ((deleteAt y Y).orderEmbOfFin
        (deleteAt_order_card y Y (mem_compl.mp (orderEmbOfFin_mem _ _ _)) hY) i) := by
  intro x y i
  change ((deleteAt x X).orderEmbOfFin
      (deleteAt_order_card x X (mem_compl.mp (orderEmbOfFin_mem _ _ _)) hX) i).val ≤ _
  have hx : x ∉ X := mem_compl.mp (orderEmbOfFin_mem _ _ _)
  have hy : y ∉ Y := mem_compl.mp (orderEmbOfFin_mem _ _ _)
  rw [deleteAt_position x X hx hX i, deleteAt_position y Y hy hY i]
  rcases (hXY i).eq_or_lt with he | hlt
  · have h := zero_before_one_iff X hX i j
    have h' := zero_before_one_iff Y hY i j
    change (x.val < (X.orderEmbOfFin hX i).val ↔ _) at h
    change (y.val < (Y.orderEmbOfFin hY i).val ↔ _) at h'
    rw [he] at h
    have hall : x < Y.orderEmbOfFin hY i ↔ y < Y.orderEmbOfFin hY i := h.trans h'.symm
    simp [he, hall]
  · have hlt' : (X.orderEmbOfFin hX i).val < (Y.orderEmbOfFin hY i).val := hlt
    split_ifs <;> omega

end Window.Location
